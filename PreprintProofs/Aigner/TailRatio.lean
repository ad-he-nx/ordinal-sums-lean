module

public import PreprintProofs.Aigner.Support
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! The probability cap in the score file. Only powers with natural
exponents are needed. Compare the whole decreasing-ratio sequence
with one geometric progression through its first term. -/
namespace Aigner.Tails
open scoped Classical
open Finset

def Rates (f : ℕ → ℚ) : Prop :=
  ∀ i j, i ≤ j → f i * f (j+1) ≤ f (i+1)*f j

lemma geometric_right {f : ℕ → ℚ} (nn : ∀ i, 0 ≤ f i) (rat : Rates f)
    {z : ℚ} {i : ℕ} (p : 0 < f i) (h : f (i+1) ≤ f i*z)
    (j : ℕ) (l : i ≤ j) : f (j+1) ≤ f j*z := by
  apply le_of_mul_le_mul_left _ p
  linarith only [rat _ _ l,mul_le_mul_of_nonneg_right h (nn j)]

lemma geometric_left {f : ℕ → ℚ} (nn : ∀ i, 0 ≤ f i) (rat : Rates f)
    {z : ℚ} (hz : 0 < z) {s : ℕ} (hp : f 0*z^s < f s) :
    ∀ i ≤ s, f 0*z^i ≤ f i := by
  intro i
  induction i with
  | zero => intro; simp
  | succ i ih =>
    intro le
    have start := ih (by omega)
    by_contra! h
    have p : 0 < f i := by
      apply pos_of_mul_pos_left (b:=z) _ hz.le
      exact lt_of_le_of_lt (nn _) (h.trans_le (by rw [pow_succ,← mul_assoc]
                                                  exact mul_le_mul_of_nonneg_right start hz.le))
    have step : f (i+1) ≤ f i*z := by
      rw [pow_succ,← mul_assoc] at h
      exact h.le.trans (mul_le_mul_of_nonneg_right start hz.le)
    apply hp.not_ge
    clear hp ih
    induction s,le using Nat.le_induction with
    | base => exact h.le
    | succ k hk b =>
      rw [pow_succ,← mul_assoc]
      exact (geometric_right nn rat p step k (by omega)).trans
        (mul_le_mul_of_nonneg_right b hz.le)

theorem geometric_limit {f : ℕ → ℚ} (nn : ∀ i, 0 ≤ f i) (rat : Rates f)
    {z : ℚ} (hz : 0 < z) {s : ℕ}
    (cap : ∑ i ∈ range (s+1), f i ≤ f 0 * ∑ i ∈ range (s+1), z^i) :
    f s ≤ f 0*z^s := by
  by_contra! h
  rw [mul_sum] at cap
  exact cap.not_gt (sum_lt_sum (fun i hi => geometric_left nn rat hz h i
    (Nat.le_of_lt_succ (mem_range.mp hi))) ⟨s,mem_range.mpr (by omega),h⟩)

variable {P : Type} [Fintype P] [PartialOrder P] {x : P}

noncomputable def tail (x : P) (j : ℕ) : ℚ :=
  ((extensions P).filter (fun f => base x+j ≤ (f x).val)).card

noncomputable def point (x : P) (j : ℕ) : ℚ := (pos x (base x+j)).card

lemma point_nn (x : P) (j : ℕ) : 0 ≤ point x j := Nat.cast_nonneg _
lemma tail_nn (x : P) (j : ℕ) : 0 ≤ tail x j := Nat.cast_nonneg _

lemma point_prev (x : P) (i : ℕ) (h : 0 < point x (i+1)) : 0 < point x i := by
  rw [point,Nat.cast_pos,card_pos,← Nat.add_assoc] at h
  rw [point,Nat.cast_pos,card_pos]
  exact previous h (by omega)

lemma tail_zero (x : P) : tail x 0 = (extensions P).card := by
  unfold tail
  rw [Finset.filter_true_of_mem]
  intro f hf
  simpa only [add_zero] using lower_rank (mem_extensions.mp hf) x

lemma tail_step (x : P) (j : ℕ) : tail x j = point x j + tail x (j+1) := by
  unfold tail point pos
  simp only [← sum_boole,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  split_ifs <;> first | omega | norm_num

lemma far (x : P) (j : ℕ) (h : Fintype.card P ≤ j) : tail x j = 0 := by
  have e : (extensions P).filter (fun f => base x+j ≤ (f x).val) = ∅ := by
    ext f
    simp only [mem_filter,notMem_empty,iff_false]
    omega
  rw [tail,e,card_empty,Nat.cast_zero]

/-- Passing from rank frequencies to upper tails. -/
lemma sum_right (x : P) (q : Rates (point x)) (i j : ℕ) (h : i ≤ j) :
    point x i * tail x (j+1) ≤ point x (i+1) * tail x j := by
  suffices ∀ n k : ℕ, i ≤ k → Fintype.card P ≤ k+n →
      point x i * tail x (k+1) ≤ point x (i+1)*tail x k from
    this (Fintype.card P) j h (by omega)
  intro n
  induction n with
  | zero =>
    intro k _ h
    rw [far x (k+1) (by omega),mul_zero]
    exact mul_nonneg (point_nn ..) (tail_nn ..)
  | succ n ih =>
    intro k ik h
    have e := ih (k+1) (by omega) (by omega)
    rw [tail_step x (k+1),tail_step x k]
    linarith only [e,q i k ik]

lemma tail_lc (x : P) (q : Rates (point x)) (i : ℕ) :
    tail x i * tail x (i+2) ≤ (tail x (i+1))^2 := by
  have g := sum_right x q i i le_rfl
  rw [show point x i = tail x i-tail x (i+1) by linarith only [tail_step x i],
    show point x (i+1) = tail x (i+1)-tail x (i+2) by linarith only [tail_step x (i+1)]] at g
  linarith only [g]

end Aigner.Tails
