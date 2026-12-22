module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Duality
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

namespace Balance
open Step

noncomputable def tau : ℝ := (Real.sqrt 433 - 9) / 16
noncomputable def lam : ℝ := (10999528681 - 3105 * Real.sqrt 433) / 31531330288

theorem sqrt_bracket : (208086:ℝ)/10000 < Real.sqrt 433 ∧ Real.sqrt 433 < (208087:ℝ)/10000 := by
  have hp := Real.sqrt_nonneg (433:ℝ)
  have e := Real.sq_sqrt (by norm_num : (0:ℝ)≤433)
  constructor <;> nlinarith

theorem tau_bounds : (738:ℝ)/1000 < tau ∧ tau < 739/1000 := by
  unfold tau
  constructor <;> linarith [sqrt_bracket.1,sqrt_bracket.2]

theorem tau_poly : 8*tau^2 + 9*tau - 11 = 0 := by
  unfold tau
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤433)]

theorem lam_bounds : (34882:ℝ)/100000 < lam ∧ lam < (348842373:ℝ)/1000000000 := by
  unfold lam
  constructor <;> linarith [sqrt_bracket.1,sqrt_bracket.2]

theorem lam_expr :
    lam = (136647 + 95703*tau)/(391716+274344*tau) := by
  have ht : (0:ℝ)<391716+274344*tau := by linarith [tau_bounds.1]
  rw [eq_div_iff ht.ne']
  unfold lam tau
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤433)]

theorem above_tau {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (h : 0 < 8*y^2+9*x*y-11*x^2) : tau*x < y := by
  by_contra! hle
  have h1 := mul_le_mul_of_nonneg_left hle hx.le
  have h2 := mul_le_mul_of_nonneg_left hle hy.le
  have h3 := mul_le_mul_of_nonneg_left hle (le_trans hy.le hle)
  have z := congrArg (fun a : ℝ => a*x^2) tau_poly
  nlinarith

theorem above_lambda {x y : ℝ} (ht : tau*x < y) :
    lam * (391716*x+274344*y) < (136647*x+95703*y) := by
  rw [lam_expr,div_mul_eq_mul_div,div_lt_iff₀ (by linarith [tau_bounds.1])]
  nlinarith

theorem endpoint_strict {x y : ℤ} (hx : 0<x) (hy : 0<y) (hq : 0 < Quad x y) :
    lam * (↑(26680572*x+14339376*y : ℤ) : ℝ) < ↑(9307314*x+5002182*y : ℤ) := by
  have x0 : 0 < (x:ℝ) := by exact_mod_cast hx
  have y0 : 0 < (y:ℝ) := by exact_mod_cast hy
  have z : 0 < 8*(y:ℝ)^2 + 9*x*(y:ℝ) - 11*(x:ℝ)^2 := by
    unfold Quad at hq; exact_mod_cast hq
  have h := above_tau x0 y0 z
  have h' : tau * (45*x+24*(y:ℝ)) < 33*x+18*(y:ℝ) := by
    have e : 33*x+18*(y:ℝ) - tau*(45*x+24*(y:ℝ)) = (18-24*tau)*(y-tau*x) := by
      nlinarith [congrArg (fun t : ℝ => t*x) tau_poly]
    apply sub_pos.mp
    rw [e]
    exact mul_pos (by linarith [tau_bounds.2]) (sub_pos.mpr h)
  push_cast
  exact (by convert above_lambda h' using 1 <;> ring)

def BalancedCut (f g : Row) (j : ℕ) : Prop :=
  0 < j ∧ j < f.length ∧ lam * (dot f g:ℝ) < (below f g j:ℝ) ∧
    lam * (dot f g:ℝ) < ((dot f g - below f g j:ℤ):ℝ)

theorem frac_strict {n m : ℤ} (hn : 0<n) (hm : num*n ≤ den*m) :
    lam*(n:ℝ)<(m:ℝ) := by
  have h : 348842373 * (n:ℝ) ≤ 1000000000 * (m:ℝ) := by
    unfold num den at hm;exact_mod_cast hm
  have h1 : (0:ℝ)<n := by exact_mod_cast hn
  linarith [mul_lt_mul_of_pos_right lam_bounds.2 h1]

end Balance
