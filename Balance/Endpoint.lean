module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Fractional
public import Balance.Window

@[expose] public section

/-! The last period sees a bounded input from the centre. Its dependence
on that input becomes exponentially small at the opposite end. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

open Step

def ratio (v : Row) : ℝ := (at0 v 1 : ℝ) / (at0 v 0 : ℝ)

theorem Window.bounds {v lo hi} (h : Window lo hi v) :
    (lo:ℝ)/1000 ≤ ratio v ∧ ratio v ≤ (hi:ℝ)/1000 := by
  obtain ⟨x,y,rfl,p,q,r⟩ := h
  have xp : (0:ℝ) < x := by exact_mod_cast p
  simp only [ratio,at0_cons_succ,at0_cons_zero]
  rw [le_div_iff₀ xp,div_le_iff₀ xp]
  have a : (lo:ℝ)*x ≤ 1000*(y:ℝ) := by exact_mod_cast q
  have b : 1000*(y:ℝ) ≤ (hi:ℝ)*x := by exact_mod_cast r
  constructor <;> linarith

theorem ratio_Q {v} (h : Window 738 819 v) : ratio (backward Q v) = phi (ratio v) := by
  obtain ⟨x,y,rfl,p,q,r⟩ := h
  rw [Q_backward]
  simp only [ratio,at0_cons_succ,at0_cons_zero,phi]
  push_cast
  have xp : (0:ℝ) < x := by exact_mod_cast p
  have yp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  field_simp

theorem ratio_copies {v} (h : Window 738 819 v) (n : ℕ) :
    ratio (backward (copies n) v) = iterPhi n (ratio v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,back_append,ratio_Q (before_copies h n),ih,iterPhi]

def exampleValue (n : ℕ) : ℝ := H (ratio (pEnd n))

theorem example_formula (n : ℕ) :
    exampleValue n = H (iterPhi (n+1) (ratio (reflectedRow n))) := by
  rw [exampleValue,pEnd,ratio_copies ((from_middle n).weaken (by decide) le_rfl)]

theorem middle_bounds (n : ℕ) : tau < ratio (reflectedRow n) ∧ ratio (reflectedRow n) < 1 := by
  have h := (from_middle n).bounds
  norm_num at h
  constructor <;> linarith [tau_bounds.2]

theorem example_error (n : ℕ) :
    lam < exampleValue n ∧ exampleValue n ≤ lam + (1/200:ℝ)^(n+1) := by
  rw [example_formula]
  obtain ⟨l,r⟩ := middle_bounds n
  obtain ⟨a,b⟩ := iter_bound l (n+1)
  obtain ⟨p,q⟩ := H_closer a
  refine ⟨p,?_⟩
  have t := mul_le_mul_of_nonneg_right
    (show ratio (reflectedRow n)-tau ≤ 1 by linarith [tau_pos])
    (show (0:ℝ) ≤ (1/200:ℝ)^(n+1) by positivity)
  linarith

theorem example_decreases (n : ℕ) : exampleValue (n+1) < exampleValue n := by
  rw [example_formula,example_formula,iter_succ (n+1)]
  have s := (from_middle (n+1)).weaken (c:=738) (by decide) le_rfl
  have h := (before_Q s).bounds
  rw [ratio_Q s] at h
  have p := (from_middle n).bounds
  norm_num at h p
  have q := (phi_closer (middle_bounds (n+1)).1).1
  exact H_strict (tau_pos.trans (iter_bound q _).1).le
    (iter_strict q (by linarith) _)

end
end Balance
