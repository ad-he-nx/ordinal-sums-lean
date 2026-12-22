module

public import AignerWeights
public import Independent.Translation

@[expose] public section

/-! The insertion reduction with the actual coefficients and their associated
rows. All three hypotheses are displayed. The score identity is a theorem. -/
namespace Aigner.Runs.Scores
open scoped Classical

/-- The outstanding numerical test, stated on rows constructed directly
from the multipliers. Each row has its own horizon and initial table. -/
def RowTests : Prop :=
  ∀ c ∈ packets, c.row.check c.h 0 ∅ c.row.initial

/-- For a fixed early labelling, no choice of rows and no expansion
hypothesis are needed. -/
theorem local_split {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
    {idx : P → ℕ} (a : Early x y z idx) (o : Opening x y z)
    (pad : ∃ v, 10 ≤ idx v) (lc : Tails.RankLC P) (checks : RowTests) :
    ∀ v, rest x y z v → x < v ∧ y < v ∧ z < v := by
  refine split_with_data lc a o a.atMost pad Packet.row (fun c m => ⟨c.fits,checks c m⟩) ?_
  intro c hc hd
  exact c.expansion a hd (of_decide_eq_true (List.all_eq_true.mp lengthsChecked c hc))
    (List.all_eq_true.mp allVerified c hc)

/-- Conditional classification by insertion for arbitrary finite nonchains. -/
theorem insertion_reduction (inputs : EarlyInputs)
    (lc : ∀ (Q : Type) [Fintype Q] [PartialOrder Q], Tails.RankLC Q)
    (checks : RowTests)
    (P : Type) [Fintype P] [PartialOrder P] (nc : ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x) :
    (AtMost P (1/3) ↔ HasBalance P (1/3)) ∧ (HasBalance P (1/3) ↔ Decomposes P) ∧
    (HasBalance P (1/3) → width P = 2) := by
  refine global_classification inputs ?_ P nc
  intro Q _ _ x y z idx a o _ pad
  exact local_split a o pad (lc Q) checks

end Aigner.Runs.Scores
