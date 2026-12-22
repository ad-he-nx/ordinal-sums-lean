module

public import Independent.Deletion
public import PreprintProofs.Aigner.Zero
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Derivation of the second moment bound used in §4 from the
deletion inequality proved in Independent.Deletion. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical

variable {r : Rel} {hit : ℕ → Bool} {S : Points}

def dur (hit : ℕ → Bool) (w : Seq) : ℚ := w.findIdx hit
def active (hit : ℕ → Bool) (w : Seq) : ℚ := if w.findIdx hit = 0 then 0 else 1
def moment (hit : ℕ → Bool) (w : Seq) := dur hit w*(1+dur hit w)

lemma reach_sum (s : OrderWords.Strict r) (hit : ℕ → Bool) (S : Points) :
    reach r hit S * mass r S = (∑ w ∈ laws r S, dur hit w)+mass r S := by
  rw [reach,score_mul s]
  simp [startAt,dur,Finset.sum_add_distrib,mass]

lemma deletes (s : OrderWords.Strict r) {i : ℕ} (p : i ∈ choices r S) (h : hit i = false) :
    reach r hit (S.erase i) ≤ reach r hit S := by
  obtain ⟨m,free⟩ := selected.mp p
  have t := reach_up s (notMem_erase i S) (free.erase i) h
  rwa [insert_erase m] at t

/-- The probability of a nonempty run is at least t/(1+t). -/
theorem first_bound (s : OrderWords.Strict r) (hit : ℕ → Bool) (S : Points) :
    (∑ w ∈ laws r S, dur hit w) ≤ reach r hit S * ∑ w ∈ laws r S, active hit w := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S; simp [nil_law,dur,active]
  rw [by_first s h,by_first s h,mul_sum]
  apply sum_le_sum
  intro i hi
  cases h : hit i with
  | true => simp [active,dur,List.findIdx_cons,h]
  | false =>
    have e (w : Seq) : dur hit (i::w) = dur hit w+1 := by simp [dur,List.findIdx_cons,h]
    have a (w : Seq) : active hit (i::w) = 1 := by simp [active,List.findIdx_cons,h]
    simp only [e,a,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    change _ + mass r (S.erase i) ≤ _ * mass r (S.erase i)
    rw [← reach_sum s]
    exact mul_le_mul_of_nonneg_right (deletes s hi h) (mass_pos s _).le

/-- Summing over the first point avoids any independence assumption. -/
theorem moment_bound (s : OrderWords.Strict r) (hit : ℕ → Bool) (S : Points) :
    (∑ w ∈ laws r S, moment hit w) ≤
      2*reach r hit S * ∑ w ∈ laws r S, dur hit w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S; simp [nil_law,moment,dur]
    rw [by_first s h,by_first s h,mul_sum]
    apply sum_le_sum
    intro i hi
    cases h : hit i with
    | true => simp [moment,dur,List.findIdx_cons,h]
    | false =>
      have e (w : Seq) : dur hit (i::w) = dur hit w+1 := by simp [dur,List.findIdx_cons,h]
      have a (w : Seq) : moment hit (i::w) = moment hit w + 2*(dur hit w+1) := by
        unfold moment
        rw [e]
        ring
      have l := ih _ (erase_ssubset (selected.mp hi).1)
      have t := reach_sum s hit (S.erase i)
      have nn : 0 ≤ ∑ w ∈ laws r (S.erase i), dur hit w :=
        sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      have g := mul_le_mul_of_nonneg_right (deletes s hi h)
        (add_nonneg nn (mass_pos s (S.erase i)).le)
      simp only [a,e,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      unfold mass at g t
      linarith only [g,t,l]

end Aigner.Deletion
