// Builds the Lean law models, confirms every finding's theorem exists and uses no `sorry`,
// and writes data/results.json. Fails loudly on any mismatch.
//   npm run check
import { execFileSync } from "node:child_process";
import { readFileSync, writeFileSync, readdirSync, unlinkSync } from "node:fs";
import { join } from "node:path";

const ROOT = new URL("../", import.meta.url).pathname;
const LEAN = ROOT;
const src = JSON.parse(readFileSync(join(ROOT, "data/findings.json"), "utf8"));

const run = (cmd, args) => execFileSync(cmd, args, { cwd: LEAN, encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });

run("lake", ["build"]);
const version = run("lean", ["--version"]).match(/version (\S+?),/)[1];

// Where each theorem lives, for links to the proof.
const where = new Map();
for (const f of readdirSync(join(LEAN, "LawCompare"))) {
  const lines = readFileSync(join(LEAN, "LawCompare", f), "utf8").split("\n");
  lines.forEach((l, i) => {
    const m = l.match(/^\s*theorem\s+(\S+)/);
    if (m) where.set(m[1], { file: `LawCompare/${f}`, line: i + 1 });
  });
}

const names = src.findings.map((f) => f.theorem);
const check = join(LEAN, "Check.lean");
writeFileSync(check, `import LawCompare\nopen LawCompare\n${names.map((n) => `#print axioms ${n}`).join("\n")}\n`);
let out;
try {
  out = run("lake", ["env", "lean", "Check.lean"]);
} catch (e) {
  console.error(e.stdout || "", e.stderr || "");
  throw new Error("A finding names a theorem that does not exist.");
} finally {
  unlinkSync(check);
}

const ALLOWED = new Set(["propext", "Classical.choice", "Quot.sound"]);
const axioms = new Map();
for (const m of out.matchAll(/'(?:LawCompare\.)?([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/g)) {
  axioms.set(m[1], m[2] ? m[2].split(",").map((s) => s.trim()) : []);
}
const lawIds = new Set(src.laws.map((l) => l.id));
for (const f of src.findings) {
  const ax = axioms.get(f.theorem);
  if (!ax) throw new Error(`No axiom report for ${f.theorem}`);
  const bad = ax.filter((a) => !ALLOWED.has(a));
  if (bad.length) throw new Error(`${f.theorem} relies on ${bad.join(", ")}`);
  if (!where.has(f.theorem)) throw new Error(`Cannot find source of ${f.theorem}`);
  for (const id of [...f.laws, ...f.quotes.map((q) => q.law)]) if (!lawIds.has(id)) throw new Error(`${f.theorem}: unknown law ${id}`);
  Object.assign(f, where.get(f.theorem), { axioms: ax });
}

writeFileSync(
  join(ROOT, "data/results.json"),
  JSON.stringify({ leanVersion: version, checkedAt: new Date().toISOString().slice(0, 10), ...src }, null, 1) + "\n",
);
console.log(`Checked ${src.findings.length} findings across ${src.laws.length} laws with Lean ${version}.`);
