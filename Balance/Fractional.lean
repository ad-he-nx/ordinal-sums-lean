module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Constant
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! Fractional linear maps. All error bounds are exact inequalities. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

def phi (x : ℝ) := (33+18*x)/(45+24*x)
def H (x : ℝ) := (136647+95703*x)/(391716+274344*x)

theorem tau_pos : 0 < tau := by linarith [tau_bounds.1]
theorem lam_pos : 0 < lam := by linarith [lam_bounds.1]

theorem phi_fixed : phi tau = tau := by
  rw [phi,div_eq_iff (by linarith [tau_pos] : (45+24*tau:ℝ)≠0)]
  nlinarith [tau_poly]

theorem phi_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phi y - phi x = 18*(y-x)/((45+24*x)*(45+24*y)) := by
  have h : 0 < 45+24*x := by linarith
  have k : 0 < 45+24*y := by linarith
  unfold phi
  field_simp
  ring

theorem H_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    H y - H x = 111780*(y-x)/((391716+274344*x)*(391716+274344*y)) := by
  have h : 0 < 391716+274344*x := by linarith
  have k : 0 < 391716+274344*y := by linarith
  unfold H
  field_simp
  ring

theorem phi_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : phi x < phi y := by
  have hy := hx.trans h.le
  rw [←sub_pos,phi_diff hx hy]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (by positivity)

theorem H_strict {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : H x < H y := by
  have hy := hx.trans h.le
  rw [←sub_pos,H_diff hx hy]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (by positivity)

theorem phi_closer {x : ℝ} (h : tau < x) :
    tau < phi x ∧ phi x - tau ≤ (x-tau) * (1/200) := by
  have hx := tau_pos.trans h
  constructor
  · exact phi_fixed ▸ phi_strict tau_pos.le h
  have e := phi_diff tau_pos.le hx.le
  rw [phi_fixed] at e
  have lo : (60:ℝ)*(60:ℝ) ≤ (45+24*tau)*(45+24*x) :=
    mul_le_mul (by linarith [tau_bounds.1]) (by linarith [tau_bounds.1])
      (by norm_num) (by linarith [tau_pos])
  rw [e,div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr h.le)]

theorem H_closer {x : ℝ} (h : tau < x) :
    lam < H x ∧ H x - lam ≤ x-tau := by
  have hx := tau_pos.trans h
  have e : lam=H tau := lam_expr
  rw [e,H_diff tau_pos.le hx.le]
  refine ⟨H_strict tau_pos.le h,?_⟩
  have lo : (1000:ℝ)*1000 ≤ (391716+274344*tau)*(391716+274344*x) :=
    mul_le_mul (by linarith [tau_pos]) (by linarith) (by norm_num) (by linarith [tau_pos])
  rw [div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr h.le)]

def iterPhi : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => phi (iterPhi n x)

theorem iter_succ (n : ℕ) (x : ℝ) : iterPhi (n+1) x = iterPhi n (phi x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg phi ih

theorem iter_bound {x : ℝ} (h : tau < x) (n : ℕ) :
    tau < iterPhi n x ∧ iterPhi n x - tau ≤ (x-tau) * (1/200)^n := by
  induction n with
  | zero => simp [iterPhi,h]
  | succ n ih =>
    have p := phi_closer ih.1
    rw [iterPhi,pow_succ,←mul_assoc]
    exact ⟨p.1,p.2.trans (mul_le_mul_of_nonneg_right ih.2 (by norm_num))⟩

theorem iter_strict {x y : ℝ} (hx : tau < x) (h : x < y) (n : ℕ) :
    iterPhi n x < iterPhi n y := by
  induction n with
  | zero => exact h
  | succ n ih => exact phi_strict (tau_pos.trans (iter_bound hx n).1).le ih

theorem exists_small_error {d : ℝ} (h : lam < d) :
    ∃ n : ℕ, lam + (1/200:ℝ)^(n+1) < d := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1/200:ℝ) < 1)
  refine ⟨n,?_⟩
  rw [pow_succ]
  linarith

end
end Balance
