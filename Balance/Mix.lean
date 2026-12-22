module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Lower

@[expose] public section

/-! Homogeneous nonnegative interpolation.  Working with integers keeps
the finite tests independent of normalization or rounding choices. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

structure Mix (a b v : Row) : Prop where
  left : a.length = v.length
  right : b.length = v.length
  coeff : ∃ p q c : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p+q ∧ 0 < c ∧
    ∀ i, c * at0 v i = p * at0 a i + q * at0 b i

theorem mix_self (v : Row) : Mix v v v :=
  ⟨rfl,rfl,1,0,1,by decide,by decide,by decide,by decide,by simp⟩

theorem mix_of_bounds {x y lo hi : ℤ} (h : lo < hi) (p : 0 < x)
    (l : lo*x ≤ 1000*y) (r : 1000*y ≤ hi*x) : Mix [1000,lo] [1000,hi] [x,y] := by
  refine ⟨rfl,rfl,hi*x-1000*y,1000*y-lo*x,1000*(hi-lo),
    by omega,by omega,?_,by omega,?_⟩
  · nlinarith
  intro i
  match i with
  | 0 => simp;ring
  | 1 => simp;ring
  | _+2 => simp

theorem Mix.push {a b v} (m : Mix a b v) (s : Step) :
    Mix (Balance.push s a) (Balance.push s b) (Balance.push s v) := by
  have l : (Balance.push s a).length = (Balance.push s v).length := by simp [m.left]
  have r : (Balance.push s b).length = (Balance.push s v).length := by simp [m.right]
  obtain ⟨p,q,c,hp,hq,hpq,hc,z⟩ := m.coeff
  refine ⟨l,r,p,q,c,hp,hq,hpq,hc,?_⟩
  intro i
  by_cases h : i < (Balance.push s v).length
  · have prev : ∀ j, c * at0 (0::v) j = p * at0 (0::a) j + q * at0 (0::b) j := by
      intro j;cases j <;> simp [z]
    rw [push_at _ _ _ h,push_at s a i (by omega),push_at s b i (by omega),
        mul_add c,prev,z];ring
  rw [at0_out (show (Balance.push s v).length ≤ i by omega),
      at0_out (show (Balance.push s a).length ≤ i by omega),
      at0_out (show (Balance.push s b).length ≤ i by omega)]
  simp

theorem Mix.forward {a b v} (m : Mix a b v) (w : List Step) :
    Mix (Balance.forward w a) (Balance.forward w b) (Balance.forward w v) := by
  induction w generalizing a b v with
  | nil => exact m
  | cons s w ih => exact ih (m.push s)

theorem Mix.backward {a b v} (m : Mix a b v) (w : List Step) :
    Mix (Balance.backward w a) (Balance.backward w b) (Balance.backward w v) := by
  induction w with
  | nil => exact m
  | cons s w ih => exact ih.push s.dual

theorem scaled_dot (a b v g : Row) (p q c : ℤ)
    (e : ∀ i, c * at0 v i = p * at0 a i + q * at0 b i) :
    c * dot v g = p * dot a g + q * dot b g := by
  induction g generalizing a b v with
  | nil => simp
  | cons x g ih =>
    have step : ∀ u : Row, dot u (x::g) = at0 u 0 * x + dot u.tail g := by
      intro u;cases u <;> simp [dot]
    have tl : ∀ (u : Row) (i : ℕ), at0 u.tail i = at0 u (i+1) := by
      intro u i; cases u <;> rfl
    rw [step,step,step,mul_add,ih a.tail b.tail v.tail (by intro i;simp only [tl];exact e _),
      ←mul_assoc,e]
    ring

theorem below_flip (a b : Row) (i : ℕ) : below a b i = below b a i := by
  rw [below_both,below_both b a,dot_flip]

/-- Positive if the chosen side of the cut is strictly below 0.34882. -/
def margin (right : Bool) (i : ℕ) (f g : Row) : ℤ :=
  34882 * dot f g - 100000 * (if right then dot f g - below f g i else below f g i)

theorem margin_flip (s i f g) : margin s i f g=margin s i g f := by
  unfold margin;rw [dot_flip,below_flip]

theorem Mix.margin {a b v} (m : Mix a b v) {g : Row} {s : Bool} {i : ℕ}
    (h₁ : 0 < Balance.margin s i a g) (h₂ : 0 < Balance.margin s i b g) :
    0 < Balance.margin s i v g := by
  obtain ⟨p,q,c,hp,hq,hpq,hc,z⟩ := m.coeff
  have dt := scaled_dot a b v g p q c z
  have db : c * below v g i = p * below a g i + q * below b g i := by
    apply scaled_dot
    intro j
    simp only [at0_take]
    split <;> simp [z]
  have eq : c * Balance.margin s i v g =
      p * Balance.margin s i a g + q * Balance.margin s i b g := by
    unfold Balance.margin
    cases s <;> simp <;> linarith
  have pos : 0 < p * Balance.margin s i a g + q * Balance.margin s i b g := by
    rcases lt_or_eq_of_le hp with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos h h₁) (mul_nonneg hq h₂.le)
    subst p
    simpa using mul_pos (show 0 < q by omega) h₂
  exact pos_of_mul_pos_right (eq.symm ▸ pos) hc.le

theorem four_corners {a b v x y w : Row} (m : Mix a b v) (n : Mix x y w)
    {s : Bool} {i : ℕ} (h₁ : 0 < margin s i a x) (h₂ : 0 < margin s i a y)
    (h₃ : 0 < margin s i b x) (h₄ : 0 < margin s i b y) : 0 < margin s i v w := by
  rw [margin_flip]
  apply n.margin <;> rw [margin_flip]
  · exact m.margin h₁ h₃
  exact m.margin h₂ h₄

end
end Balance
