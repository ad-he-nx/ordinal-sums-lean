module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.PosetLower

@[expose] public section

/-! External components multiply every weight at a layer by the same
positive integer. Thus the cut probabilities remain unchanged. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section


def scaleR (p : ℤ) (f : Row) : Row := f.map (fun x => p*x)

@[simp] theorem scale_len (p f) : (scaleR p f).length = f.length := by simp [scaleR]
@[simp] theorem scale_one (p) : scaleR p [1] = [p] := by simp [scaleR]

theorem scale_at (p f i) : at0 (scaleR p f) i = p*at0 f i := by
  by_cases h : i < f.length
  · rw [at0_in (by simpa using h),at0_in h]
    simp [scaleR]
  rw [at0_out (by simp;omega),at0_out (by omega),mul_zero]

theorem scale_push (p f s) : push s (scaleR p f) = scaleR p (push s f) := by
  apply row_ext (by simp)
  intro i h
  rw [push_at _ _ _ h,scale_at p (push s f),push_at s f i (by simpa using h),scale_at p f]
  have e : 0 :: scaleR p f = scaleR p (0::f) := by simp [scaleR]
  rw [e,scale_at,mul_add]

theorem scale_fwd (p w f) : forward w (scaleR p f) = scaleR p (forward w f) := by
  induction w generalizing f with
  | nil => rfl
  | cons s w ih => rw [fwd_cons,scale_push,ih,fwd_cons]

theorem scale_back (p w f) : backward w (scaleR p f) = scaleR p (backward w f) := by
  induction w with
  | nil => rfl
  | cons s w ih => rw [back_cons,ih,scale_push,back_cons]

theorem scale_dot (p q f g) : dot (scaleR p f) (scaleR q g) = (p*q)*dot f g := by
  induction f generalizing g with
  | nil => simp [scaleR,dot]
  | cons a f ih =>
    cases g with
    | nil => simp [scaleR]
    | cons b g =>
      change (p*a)*(q*b) + dot (scaleR p f) (scaleR q g) = (p*q)*(a*b+dot f g)
      rw [ih];ring

theorem scale_below (p q f g i) : below (scaleR p f) (scaleR q g) i = (p*q)*below f g i := by
  have e : (scaleR p f).take i = scaleR p (f.take i) := by simp [scaleR]
  rw [below,e,scale_dot,below]

theorem scale_over {p q : ℤ} (a : 0<p) (b : 0<q) (d : ℝ) (f g : Row) (i : ℕ) :
    Over d (scaleR p f) (scaleR q g) i ↔ Over d f g i := by
  have e : (0:ℝ) < ↑(p*q:ℤ) := by exact_mod_cast mul_pos a b
  simp only [Over,scale_len,scale_dot,scale_below,←mul_sub]
  rw [Int.cast_mul (p*q),Int.cast_mul (p*q),Int.cast_mul (p*q),
    mul_left_comm d (↑(p*q:ℤ):ℝ),mul_lt_mul_iff_right₀ e,mul_lt_mul_iff_right₀ e]

end
end Balance
