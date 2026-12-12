# lean-ai-policy

US federal and state AI laws written in [Lean](https://lean-lang.org), so a proof checker can show where they repeat each other, where one is stricter, where nothing applies and where two cannot both stand.

Each law's coverage tests, incident deadlines, catastrophe definitions and preemption terms are copied from its text (quoted in `data/provisions.json`) and written as Lean definitions. Every finding is a theorem that Lean checks.

## What it covers

11 laws and bills:

| In force | Pending |
|---|---|
| California SB 53 (frontier AI transparency) | California AB 1 (ASSURE Act), SB 27 |
| New York RAISE Act, as rewritten in 2026 | New York S10731 ("RAISE 2.0") |
| California SB 243 (companion chatbots) | H.R. 9925 FRONTIER Act, S. 5576, H.R. 11157 RSI Safety Act |
| | S. 3062 GUARD Act, H.R. 7757 KIDS Act (SAFE BOTs) |

## What it finds

19 results (`data/results.json`):

- **Conflicts (2).** AB 1 and SB 27 rewrite California's definition of "catastrophic risk" differently (harm to one person against more than 50), so both cannot be enacted as written. The FRONTIER Act, as introduced, would block AB 1's 24-hour incident deadline.
- **Gaps (4).** Neither law in force asks a frontier developer under $500 million in revenue for a safety framework, and neither covers models trained with 10^26 operations or fewer. 17-year-olds fall outside the KIDS Act.
- **One law stricter (4).** New York's 72-hour incident deadline makes California's 15 days redundant for companies under both.
- **Same or overlapping (9).** California and New York cover the same companies and define a catastrophe the same way.

The conflicts and gaps are stated in the fault types of Lexifina's [lean-us-law](https://github.com/lexifina/lean-us-law), whose logic kernel is in `Logic/`.

`data/lexifina.json` also lists the errors Lexifina found in federal AI, chip and export law and in California's AI statutes.

## Limits

A proof shows a result follows from the numbers and definitions as written here. It does not show they were written correctly, which is why every finding quotes the text it rests on. Not modeled: capability-based coverage tests, duties other than incident reporting and safety frameworks, how a court would read "new substantive obligations", and amounts left blank in AB 1 and SB 27.

## Build and check

Requires Lean 4.36 (`brew install elan-init`, then `elan default stable`).

```sh
npm run check      # lake build, confirm every finding's theorem exists and uses no sorry, write data/results.json
npm run lexifina   # refresh data/lexifina.json from Lexifina's published results
```

## Use the data

```sh
npm install github:isabellereks/lean-ai-policy
```

```js
import results from "lean-ai-policy/results.json" with { type: "json" };
```

Used by Tracking the Frontier.

## License

Code: MIT. `Logic/Kernel/` and `data/lexifina.json` come from Lexifina under CC0 1.0. Quoted statute and bill text is government text.
