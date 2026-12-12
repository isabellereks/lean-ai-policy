/-!
# The shared vocabulary for comparing frontier AI laws

Each law is reduced to the facts a compliance lawyer would check first:
who it covers, how fast a safety incident must be reported, what counts as
a catastrophe, and the largest fine. Every number in `Laws.lean` is copied
from the statute or bill text quoted in `data/lean/results.json`.

Money is in whole US dollars, compute in operations (FLOP), time in hours.
-/

namespace LawCompare

/-- The facts about a developer that coverage rules turn on. -/
structure Developer where
  /-- Operations used to train its largest model, fine-tuning included. -/
  trainingOps : Nat
  /-- Annual gross revenue in the prior calendar year, affiliates included. -/
  revenueUsd : Nat
  /-- Spending on frontier AI research and development in the last 12 months. -/
  rdSpend12Usd : Nat
  /-- Spending on AI development over the last 36 months. -/
  rdSpend36Usd : Nat
  /-- Spending on training AI models in the last 12 months. -/
  trainingSpend12Usd : Nat
  deriving Repr, DecidableEq

/-- How a federal law treats state laws on the same subject. -/
inductive Preemption where
  | none     -- says nothing; ordinary conflict rules apply
  | floor    -- states may add stronger protections
  | ceiling  -- states may not add new obligations
  deriving Repr, DecidableEq

/-- A law, as far as this comparison models it. `none` means the law has no such rule. -/
structure Law where
  id : String
  /-- Does the law's main duty (a safety framework or protocol) apply to this developer? -/
  covers : Developer → Bool
  /-- Hours allowed to report a safety incident. -/
  reportHours : Option Nat
  /-- Hours allowed when there is an imminent risk of death or serious injury. -/
  imminentHours : Option Nat
  /-- A harm is catastrophic at this many deaths or serious injuries. -/
  catastrophePeople : Option Nat
  /-- …or at this much property damage. -/
  catastropheUsd : Option Nat
  /-- How the law treats state rules on the same subject. -/
  preemption : Preemption := .none

/-! ## Relationships between two laws -/

/-- Both laws apply to exactly the same developers. -/
def SameCoverage (a b : Law) : Prop := ∀ d, a.covers d = b.covers d

/-- Every developer `a` covers, `b` covers too. -/
def CoveredWithin (a b : Law) : Prop := ∀ d, a.covers d = true → b.covers d = true

/-- Some developer is covered by `a` but not by `b`. -/
def CoverageGap (a b : Law) : Prop := ∃ d, a.covers d = true ∧ b.covers d = false

/-- Some developer is covered by both. -/
def Overlap (a b : Law) : Prop := ∃ d, a.covers d = true ∧ b.covers d = true

/-- Meeting `a`'s reporting deadline always meets `b`'s. -/
def ReportsAtLeastAsFast (a b : Law) : Prop :=
  ∃ ha hb, a.reportHours = some ha ∧ b.reportHours = some hb ∧ ∀ t, t ≤ ha → t ≤ hb

/-- One report can satisfy both laws' deadlines (so they cannot conflict on timing). -/
def DeadlinesCompatible (a b : Law) : Prop :=
  ∀ ha hb, a.reportHours = some ha → b.reportHours = some hb → ∃ t, t ≤ ha ∧ t ≤ hb

/-- Every harm `b` calls catastrophic, `a` does too (people count). -/
def BroaderCatastrophe (a b : Law) : Prop :=
  ∃ pa pb, a.catastrophePeople = some pa ∧ b.catastrophePeople = some pb ∧ ∀ n, pb ≤ n → pa ≤ n

/-- Any two deadlines are compatible: reporting at hour 0 meets both. -/
theorem deadlines_always_compatible (a b : Law) : DeadlinesCompatible a b := by
  intro ha hb _ _
  exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩

/-- A shorter-or-equal deadline subsumes a longer one. -/
theorem reports_of_le {a b : Law} {ha hb : Nat}
    (h1 : a.reportHours = some ha) (h2 : b.reportHours = some hb) (h : ha ≤ hb) :
    ReportsAtLeastAsFast a b :=
  ⟨ha, hb, h1, h2, fun _ ht => Nat.le_trans ht h⟩

/-- A lower people threshold catches every harm a higher one does. -/
theorem broader_of_le {a b : Law} {pa pb : Nat}
    (h1 : a.catastrophePeople = some pa) (h2 : b.catastrophePeople = some pb) (h : pa ≤ pb) :
    BroaderCatastrophe a b :=
  ⟨pa, pb, h1, h2, fun _ hn => Nat.le_trans h hn⟩

/-- Under a federal ceiling, a state deadline shorter than the federal one is a new obligation
and cannot be enforced. Under a floor or no preemption clause, it stands. -/
def StateDeadlineSurvives (fed state : Law) : Prop :=
  match fed.preemption, fed.reportHours, state.reportHours with
  | .ceiling, some f, some s => f ≤ s
  | _, _, _ => True

instance (fed state : Law) : Decidable (StateDeadlineSurvives fed state) := by
  unfold StateDeadlineSurvives
  split <;> infer_instance

end LawCompare
