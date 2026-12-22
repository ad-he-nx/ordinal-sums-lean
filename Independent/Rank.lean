module

public import PreprintProofs.Aigner.TailRatio

@[expose] public section

/-! The precise rank inequality needed by the tail argument. Only the
distribution of one rank is involved (Stanley's log-concavity theorem).
It enters as a premise, with the normalization fixed by Tails.point. -/
namespace Aigner.Tails
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P]

def RankLC (P : Type) [Fintype P] [PartialOrder P] : Prop :=
  ∀ (x : P) (j : ℕ), point x j * point x (j+2) ≤ point x (j+1) ^ 2

lemma ordered_rates {f : ℕ → ℚ} (nn : ∀ i, 0 ≤ f i)
    (prev : ∀ i, 0 < f (i+1) → 0 < f i)
    (lc : ∀ i, f i * f (i+2) ≤ f (i+1)^2) {i j : ℕ} (h : i ≤ j) :
    f i * f (j+1) ≤ f (i+1) * f j := by
  induction j, h using Nat.le_induction with
  | base => exact le_of_eq (mul_comm ..)
  | succ j _ ih =>
    rcases (nn (j+2)).eq_or_lt with z|p
    · rw [← z,mul_zero]
      exact mul_nonneg (nn _) (nn _)
    apply le_of_mul_le_mul_left _ (prev j (prev (j+1) p))
    have l := mul_le_mul_of_nonneg_left (lc j) (nn i)
    have r := mul_le_mul_of_nonneg_right ih (nn (j+1))
    linarith only [l,r]

theorem ordered_tails (lc : RankLC P) (x : P) : Rates (tail x) := by
  have rate : Rates (point x) := fun _ _ h =>
    ordered_rates (point_nn x) (point_prev x) (lc x) h
  have prev (i : ℕ) (h : 0 < tail x (i+1)) : 0 < tail x i := by
    rw [tail_step]
    exact add_pos_of_nonneg_of_pos (point_nn _ _) h
  exact fun _ _ h => ordered_rates (tail_nn x) prev (tail_lc x rate) h

end Aigner.Tails
