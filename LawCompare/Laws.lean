import LawCompare.Basic

/-!
# The laws and bills, and what follows from them

Numbers come from the quoted text in `data/lean/provisions.json`. Conventions:
* "more than 10^26 operations" is `10^26 < ops`; "not less than" is `≤`.
* "more than 50 people" is stored as 51, the smallest count that qualifies; "at least one person" as 1.
* 15 days is 360 hours.
* Only compute and spending tests are modeled. Capability-based triggers (AB 1's "dangerous
  capabilities", RAISE 2.0's designations, S. 5576, the RSI Safety Act's alternative test) are not.
-/

namespace LawCompare

/-! ## Frontier developer laws -/

/-- California SB 53 (in force 2026-01-01). Framework duty: large frontier developers. -/
def sb53 : Law where
  id := "ca-sb53"
  covers d := decide (10^26 < d.trainingOps) && decide (500_000_000 < d.revenueUsd)
  reportHours := some (15 * 24)
  imminentHours := some 24
  catastrophePeople := some 51
  catastropheUsd := some 1_000_000_001

/-- New York RAISE Act as rewritten by chapter 96 of 2026 (effective 2027-01-01). -/
def raise : Law where
  id := "ny-raise-final"
  covers d := decide (10^26 < d.trainingOps) && decide (500_000_000 < d.revenueUsd)
  reportHours := some 72
  imminentHours := some 24
  catastrophePeople := some 51
  catastropheUsd := some 1_000_000_001

/-- New York S10731, "RAISE 2.0" (pending). Compute floor drops to 10^25; revenue test replaced by
more than $1B of R&D over 36 months. -/
def raise2 : Law where
  id := "ny-s10731-raise-2"
  covers d := decide (10^25 < d.trainingOps) && decide (1_000_000_000 < d.rdSpend36Usd)
  reportHours := some 72
  imminentHours := some 24
  catastrophePeople := some 51
  catastropheUsd := some 1_000_000_001

/-- California AB 1, ASSURE Act (introduced 2026-12-07). Large frontier developer: more than
$100M of frontier R&D in 12 months. The property-damage threshold is blank in the bill. -/
def ab1 : Law where
  id := "ca-ab1-2027"
  covers d := decide (10^25 < d.trainingOps) && decide (100_000_000 < d.rdSpend12Usd)
  reportHours := some 24
  imminentHours := some 1
  catastrophePeople := some 1
  catastropheUsd := none

/-- California SB 27 (introduced 2026-12-07). Very large frontier developer: more than $1B in 12 months. -/
def sb27 : Law where
  id := "ca-sb27-2027"
  covers d := decide (10^25 < d.trainingOps) && decide (1_000_000_000 < d.rdSpend12Usd)
  reportHours := some (15 * 24)
  imminentHours := some 24
  catastrophePeople := some 51
  catastropheUsd := some 1_000_000_001

/-- H.R. 9925, FRONTIER Act, as introduced 2026-07-23. Section 9(b) is a ceiling. -/
def frontierAct : Law where
  id := "us-hr9925-frontier-act"
  covers d := decide (10^26 < d.trainingOps) && decide (50_000_000 < d.revenueUsd)
    && decide (1_000_000_000 ≤ d.rdSpend36Usd)
  reportHours := some 72
  imminentHours := some 24
  catastrophePeople := some 51
  catastropheUsd := some 1_000_000_001
  preemption := .ceiling

/-- S. 5576, AI Risk Management and Security Act. Coverage is capability-based, so not modeled here. -/
def s5576 : Law where
  id := "us-s5576-ai-rmsa"
  covers _ := false
  reportHours := some (30 * 24)
  imminentHours := some 72
  catastrophePeople := none
  catastropheUsd := none

/-- H.R. 11157, RSI Safety Act: at least 10^25 operations and at least $100M training spend in 12 months. -/
def rsiAct : Law where
  id := "us-hr11157-rsi-safety-act"
  covers d := decide (10^25 ≤ d.trainingOps) && decide (100_000_000 ≤ d.trainingSpend12Usd)
  reportHours := none
  imminentHours := none
  catastrophePeople := none
  catastropheUsd := none

/-! ### Findings -/

/-- SB 53 and RAISE apply their framework duty to exactly the same developers. -/
theorem sb53_raise_same_coverage : SameCoverage sb53 raise := fun _ => rfl

/-- …and use the same test for a catastrophe. -/
theorem sb53_raise_same_catastrophe :
    sb53.catastrophePeople = raise.catastrophePeople ∧ sb53.catastropheUsd = raise.catastropheUsd :=
  ⟨rfl, rfl⟩

/-- Reporting within RAISE's 72 hours always meets SB 53's 15 days. -/
theorem raise_deadline_meets_sb53 : ReportsAtLeastAsFast raise sb53 :=
  reports_of_le rfl rfl (by decide)

/-- The FRONTIER Act copies RAISE's 72-hour deadline. -/
theorem frontier_matches_raise_deadline : frontierAct.reportHours = raise.reportHours := rfl

/-- FRONTIER's revenue bar is $50M (with $1B of AI spending over 36 months), so a developer with
$400M in revenue can be covered federally but not by SB 53. -/
theorem frontier_reaches_past_sb53 : CoverageGap frontierAct sb53 :=
  ⟨⟨10^26 + 1, 400_000_000, 0, 2_000_000_000, 0⟩, by decide, by decide⟩

/-- AB 1 calls a harm to a single person catastrophic; SB 53 needs more than 50. -/
theorem ab1_broader_catastrophe : BroaderCatastrophe ab1 sb53 :=
  broader_of_le rfl rfl (by decide)

/-- AB 1's 24 hours is stricter than RAISE's 72. -/
theorem ab1_deadline_meets_raise : ReportsAtLeastAsFast ab1 raise :=
  reports_of_le rfl rfl (by decide)

/-- AB 1 and SB 27 both rewrite § 22757.11. A harm to 1 to 50 people is catastrophic under one
version and not the other, so both cannot be enacted as written. -/
theorem ab1_sb27_definitions_clash :
    ∃ n, (∃ p, ab1.catastrophePeople = some p ∧ p ≤ n) ∧ (∃ p, sb27.catastrophePeople = some p ∧ n < p) :=
  ⟨1, ⟨1, rfl, by decide⟩, ⟨51, rfl, by decide⟩⟩

/-- A developer that trained a model past 10^26 operations but had $499M in revenue gets no framework
duty under either law in force (SB 53 and RAISE). -/
theorem in_force_gap_revenue :
    ∃ d, d.trainingOps > 10^26 ∧ sb53.covers d = false ∧ raise.covers d = false :=
  ⟨⟨10^26 + 1, 499_000_000, 900_000_000, 2_000_000_000, 900_000_000⟩, by decide, by decide, by decide⟩

/-- Four pending bills would cover that same developer. -/
theorem pending_bills_close_revenue_gap :
    ∃ d, sb53.covers d = false ∧ raise.covers d = false ∧
      ab1.covers d = true ∧ raise2.covers d = true ∧ frontierAct.covers d = true ∧ rsiAct.covers d = true :=
  ⟨⟨10^26 + 1, 499_000_000, 900_000_000, 2_000_000_000, 900_000_000⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Between 10^25 and 10^26 operations, no law in force applies, whatever the developer's size. -/
theorem in_force_gap_compute :
    ∀ d : Developer, d.trainingOps ≤ 10^26 → sb53.covers d = false ∧ raise.covers d = false := by
  intro d h
  have : ¬ (10^26 < d.trainingOps) := Nat.not_lt.mpr h
  simp [sb53, raise, this]

/-- SB 27 covers only developers AB 1 also covers. -/
theorem sb27_within_ab1 : CoveredWithin sb27 ab1 := by
  intro d h
  simp only [sb27, ab1, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Nat.lt_trans (by decide) h.2⟩

/-- As introduced, the FRONTIER Act is a ceiling with a 72-hour deadline, so California could not keep
AB 1's 24-hour rule for the developers it covers. -/
theorem frontier_ceiling_blocks_ab1 : ¬ StateDeadlineSurvives frontierAct ab1 := by decide

/-- RAISE's own deadline would survive it: it is the same 72 hours. -/
theorem frontier_ceiling_keeps_raise : StateDeadlineSurvives frontierAct raise := by decide

/-- S. 5576 gives 30 days; any developer covered by it and by RAISE meets both by reporting within 72 hours. -/
theorem raise_deadline_meets_s5576 : ReportsAtLeastAsFast raise s5576 :=
  reports_of_le rfl rfl (by decide)

/-- No two of these laws' incident deadlines conflict: one early report satisfies all of them. -/
theorem all_deadlines_compatible :
    ∀ a ∈ [sb53, raise, raise2, ab1, sb27, frontierAct, s5576],
    ∀ b ∈ [sb53, raise, raise2, ab1, sb27, frontierAct, s5576], DeadlinesCompatible a b :=
  fun a _ b _ => deadlines_always_compatible a b

/-! ## Chatbots and minors -/

structure ChatbotLaw where
  id : String
  /-- Protections apply to users younger than this. -/
  minorUnder : Nat
  /-- A take-a-break reminder is due after this many hours of continuous use. -/
  breakHours : Option Nat
  preemption : Preemption

/-- California SB 243 (in force 2026-01-01): reminders "at least every three hours" for known minors. -/
def sb243 : ChatbotLaw := { id := "ca-sb243", minorUnder := 18, breakHours := some 3, preemption := .none }
/-- GUARD Act as reported: minor means under 18; a floor for state law. -/
def guard : ChatbotLaw := { id := "us-s3062-guard-act", minorUnder := 18, breakHours := none, preemption := .floor }
/-- KIDS Act, SAFE BOTs title: minor means under 17; preempts only conflicting law, floor for minors. -/
def kidsAct : ChatbotLaw := { id := "us-hr7757-kids-act-safe-bots", minorUnder := 17, breakHours := some 3, preemption := .floor }

/-- SB 243 and the KIDS Act require the same three-hour break reminder. -/
theorem sb243_kids_same_break : sb243.breakHours = kidsAct.breakHours := rfl

/-- A 17-year-old is a minor under GUARD and SB 243 but not under the KIDS Act. -/
theorem seventeen_year_old_gap :
    17 < guard.minorUnder ∧ 17 < sb243.minorUnder ∧ ¬ 17 < kidsAct.minorUnder := by decide

/-- Neither federal chatbot bill is a ceiling, so neither would displace SB 243. -/
theorem chatbot_bills_leave_sb243 : guard.preemption ≠ .ceiling ∧ kidsAct.preemption ≠ .ceiling := by decide

end LawCompare
