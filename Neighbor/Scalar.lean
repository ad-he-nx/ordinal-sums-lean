module

public import Balance.Theorem
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-! A scalar estimate for an integer-valued variable with log-concave
cumulative counts. All constants are rational. -/
namespace Neighbor
open Finset
open scoped Classical
noncomputable section

private def poly (u i : ℝ) :=
  1 + i*u + i*(i-1)*u^2/2 + i*(i-1)*(i-2)*u^3/4

private theorem truncated (u : ℝ) (hu : 0 ≤ u) (n : ℕ) (h : (n:ℝ)*u ≤ 1) :
    (1+u)^n ≤ poly u n := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    push_cast at h ⊢
    have hh : (n:ℝ)*u ≤ 1 := by linarith
    have nn : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      cases n with
      | zero => norm_num
      | succ k => push_cast;rw [add_sub_cancel_right];positivity
    have r : 0 ≤ 1-((n:ℝ)-2)*u := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih hh) (by linarith : 0 ≤ 1+u)).trans
    unfold poly
    linarith only [mul_nonneg (mul_nonneg nn (pow_nonneg hu 3)) r]

private theorem at_integer (k : ℕ) (h : 5 ≤ k) :
    7/20 * (k:ℝ) * (1+1/(k:ℝ))^k ≤ k-11/20 := by
  have n : (5:ℝ) ≤ k := by exact_mod_cast h
  have pos : 0 < (k:ℝ) := by linarith
  have u := truncated (1/(k:ℝ)) (by positivity) k (by field_simp; exact le_rfl)
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 7/20 * (k:ℝ))).trans
  unfold poly
  field_simp
  nlinarith only [n,sq_nonneg ((k:ℝ)-5)]

theorem to_integer {t : ℝ} (k : ℕ) (hp : 0 < t)
    (lo : (k:ℝ) ≤ t + 1) (hi : t ≤ k) :
    t*(1+1/t)^k ≤ (k:ℝ)*(1+1/(k:ℝ))^k := by
  have kp := lt_of_lt_of_le hp hi
  let r := (1+1/(k:ℝ))/(1+1/t)
  have rg : 0 ≤ r := by unfold r;positivity
  have small : t ≤ (k:ℝ)*(1+(k:ℝ)*(r-1)) := by
    unfold r
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]
  have br := one_add_mul_le_pow (by linarith : -2 ≤ r-1) k
  rw [show 1+(r-1) = r by ring] at br
  have v := small.trans (mul_le_mul_of_nonneg_left br kp.le)
  unfold r at v
  rwa [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)] at v

private theorem upper_step {t : ℝ} (h : 7/10 ≤ t) :
    ∃ k : ℕ, 7/20*t*(1+1/t)^k ≤ k-11/20 := by
  have ht : 0 < t := by linarith
  by_cases a : t ≤ 29/20
  · refine ⟨2,?_⟩
    push_cast
    field_simp
    nlinarith only [h,a,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr a)]
  by_cases b : t ≤ 5/2
  · refine ⟨3,?_⟩
    push_cast
    field_simp
    have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_not_ge a))
      (sub_nonneg.mpr b)) (by linarith : 0 ≤ 20*t-1)
    linarith only [m,b,le_of_not_ge a]
  by_cases d : t ≤ 4
  · refine ⟨4,?_⟩
    push_cast
    field_simp
    have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_not_ge b))
      (sub_nonneg.mpr d)) (by positivity : 0 ≤ 28*t^2+18*t+5)
    linarith only [m,d,le_of_not_ge b]
  let k := ⌊t⌋₊+1
  have w : (k:ℝ) ≤ t+1 := by unfold k;push_cast;linarith [Nat.floor_le ht.le]
  have z : t < (k:ℝ) := by unfold k;push_cast;exact Nat.lt_floor_add_one _
  have K : 5 ≤ k := by
    have : (4:ℝ) < k := by linarith
    exact_mod_cast this
  refine ⟨k,?_⟩
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (to_integer k ht w z.le)
    (by norm_num : (0:ℝ) ≤ 7/20)).trans
  rw [←mul_assoc]
  exact at_integer k K

/-- Two bounds on the mean. The second uses a cap on the first positive mass. -/
theorem numerical {p b d : ℝ} (hp : 0 < p) (hq : p ≤ 7/20) (hb : 0 < b)
    (test : ∀ k : ℕ, (k:ℝ) - p * (p/b) * (1 + 1/(p/b))^k ≤ d) :
    23/50 ≤ d ∧ (b ≤ 1/2 → 11/20 ≤ d) := by
  let t := p / b
  have ht : 0 < t := by unfold t;positivity
  have eq : p = b*t := by unfold t;field_simp
  have check (k : ℕ) : (k:ℝ) - 7/20*t*(1+1/t)^k ≤ d := by
    apply le_trans _ (test k)
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq ht.le) (by positivity)
  by_cases a : 7/10 ≤ t
  · obtain ⟨k,l⟩ := upper_step a
    have r := check k
    exact ⟨by linarith,fun _ => by linarith⟩
  constructor
  · by_cases s : t ≤ 7/13
    · have h := check 1
      push_cast at h
      rw [pow_one] at h
      field_simp at h
      linarith
    have m := check 2
    push_cast at m
    field_simp at m
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [m,le_of_not_ge s,le_of_not_ge a,
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge s)) (sub_nonneg.mpr (le_of_not_ge a))]
  intro low
  have m : (2:ℝ)-p*t*(1+1/t)^2 ≤ d := by simpa only [Nat.cast_ofNat] using test 2
  rw [eq] at m
  have re : b*t*t*(1+1/t)^2 = b*(1+t)^2 := by field_simp;ring
  rw [re] at m
  nlinarith [mul_le_mul_of_nonneg_right low (sq_nonneg (1+t)),
    mul_nonneg (sub_nonneg.mpr (le_of_not_ge a)) (by positivity : 0 ≤ 7/10+t)]

end
end Neighbor

