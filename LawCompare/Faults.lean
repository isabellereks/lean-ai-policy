import Logic
import LawCompare.Laws

/-!
# The findings, as faults in Lexifina's theory of sound law

`Logic.Kernel.Law` (vendored from lexifina/lean-us-law) says a body of law is sound when it is consistent
(no two rules yield clashing answers in one case) and complete (every case it is meant to settle gets an
answer). Each fault below is a witness that one of those fails, built from the numbers in `Laws.lean`.
-/

namespace LawCompare
open Logic

/-! ## AB 1 and SB 27: one term, two meanings -/

/-- Both bills rewrite "catastrophic risk" in B&P § 22757.11. A thing here is the number of people killed or
seriously injured in one incident. AB 1: at least one. SB 27: more than 50. One person is in the first and not the second. -/
def ab1Sb27Catastrophe : DefinitionConflict Nat where
  term := "catastrophic risk"
  first_cite := "Cal. AB 1 (2027), B&P § 22757.11(d) as proposed"
  second_cite := "Cal. SB 27 (2027), B&P § 22757.11(c)(1) as proposed"
  first n := ab1.catastrophePeople.getD 0 ≤ n
  second n := sb27.catastrophePeople.getD 0 ≤ n
  thing := 1
  in_first := by decide
  not_in_second := by decide

/-- Enacting both would make California's definition inconsistent. -/
theorem ab1_sb27_inconsistent : ¬ ab1Sb27Catastrophe.law.Consistent :=
  ab1Sb27Catastrophe.contradiction.inconsistent

/-! ## FRONTIER Act ceiling against AB 1's 24 hours -/

/-- The case is the hour after discovery at which a developer reports a safety incident. AB 1 prohibits
reporting later than 24 hours; FRONTIER § 4(h) permits up to 72 and § 9(b) bars states from adding to it. -/
def ab1Late : Rule Nat Norm :=
  { cite := "Cal. AB 1, B&P § 22757.13(c)(1)", covers := fun t => 24 < t, yields := fun _ => Norm.mustNot }

def frontierWindow : Rule Nat Norm :=
  { cite := "H.R. 9925 §§ 4(h)(1), 9(b)", covers := fun t => t ≤ 72, yields := fun _ => Norm.may }

def incidentTiming : Logic.Law Nat Norm where
  rules := [ab1Late, frontierWindow]
  clash := Norm.Clash

/-- Reporting at hour 48: AB 1 forbids it, the FRONTIER Act permits it and forbids states to say otherwise. -/
def frontierAb1 : Contradiction incidentTiming where
  case := 48
  first := ab1Late
  second := frontierWindow
  first_mem := List.Mem.head _
  second_mem := List.Mem.tail _ (List.Mem.head _)
  first_covers := by show 24 < 48; decide
  second_covers := by show 48 ≤ 72; decide
  clash := by show Norm.Clash .mustNot .may; decide

theorem frontier_ab1_inconsistent : ¬ incidentTiming.Consistent := frontierAb1.inconsistent

/-! ## A gap in the laws in force -/

/-- The framework duty under the laws in force, as a body of law over developers. -/
def inForceFramework : Logic.Law Developer Norm where
  rules := [
    { cite := "Cal. B&P § 22757.12(a)", covers := fun d => sb53.covers d = true, yields := fun _ => Norm.must },
    { cite := "N.Y. GBL § 1421(1)", covers := fun d => raise.covers d = true, yields := fun _ => Norm.must } ]
  clash := Norm.Clash

/-- The cases it is meant to settle: developers that trained a model past 10^26 operations. -/
def frontierDevelopers (d : Developer) : Prop := 10^26 < d.trainingOps

/-- A frontier developer with $499M in revenue: no rule in force lays a framework duty on it. -/
def revenueGap : Gap inForceFramework frontierDevelopers where
  case := ⟨10^26 + 1, 499_000_000, 900_000_000, 2_000_000_000, 900_000_000⟩
  in_dom := Nat.lt_succ_self _
  uncovered := by
    intro r hr
    simp only [inForceFramework, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · show ¬ (sb53.covers _ = true); decide
    · show ¬ (raise.covers _ = true); decide

theorem in_force_framework_incomplete : ¬ inForceFramework.Complete frontierDevelopers :=
  revenueGap.incomplete

end LawCompare
