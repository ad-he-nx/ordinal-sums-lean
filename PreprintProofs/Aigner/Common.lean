module

public import PreprintProofs.Aigner.SurvivalSound
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Estimates for §3 and the use of the right endpoint in §4. -/
namespace Aigner.Rank

lemma exceptional_le {t : ℚ} (lo : 0 ≤ t) (hi : t ≤ 1) : exceptional t ≤ 1/3 := by
  apply (div_le_iff₀ (by linarith : 0 < 3+3*t)).mpr
  linarith

lemma C_le {s t : ℚ} (le : s ≤ t) (hi : t ≤ 1/3) : C t ≤ C s := by
  unfold C
  rw [div_le_div_iff₀ (by linarith : 0 < 4-3*t) (by linarith : 0 < 4-3*s)]
  linarith

lemma Transition.weaken {l t u v X : ℚ} {i y : ℕ} (lo : 0 ≤ l) (le : l ≤ t)
    (hi : t ≤ 1) (hy : 8 < y)
    (tr : Transition (meanBound l) (exceptional l) i y u v X) :
    Transition (meanBound t) (exceptional t) i y u v X := by
  have ep : exceptional l ≤ exceptional t := by
    unfold exceptional
    rw [div_le_div_iff₀ (by linarith : 0 < 3+3*l) (by linarith : 0 < 3+3*t)]
    linarith
  have mp : meanBound l ≤ meanBound t := by unfold meanBound; linarith
  have ce := C_le ep (exceptional_le (lo.trans le) hi)
  have cp := coeff (lo.trans le) hi
  have ml : meanBound l ≤ X := by
    have d := tr.dx
    have r : (8:ℚ) ≤ ((y-1:ℕ):ℚ) := by exact_mod_cast (show 8 ≤ y-1 by omega)
    unfold D at d
    unfold meanBound
    linarith
  obtain ⟨dx,span,first,dy,gap,inv,last⟩ := tr
  refine ⟨dx,span,?_,dy,?_,?_,?_⟩
  · intro l' h'
    have h := first l' h'
    unfold b at h ⊢
    linarith
  · unfold b at gap ⊢
    linarith
  · by_cases p : i = 8
    · simp only [p,ite_true] at inv ⊢
      unfold C at inv ⊢
      linarith
    simp only [p,ite_false] at inv ⊢
    linarith only [inv,mul_nonneg cp (sub_nonneg.mpr mp),
      mul_nonneg (sub_nonneg.mpr ce) (sub_nonneg.mpr ml)]
  · unfold b at last ⊢
    linarith

def T : ℚ := 7/100

lemma small_limit {y : ℕ} {h : ℚ}
    (prev : (y:ℚ)-1-D + 1/3 +
      C (exceptional T)*((y:ℚ)-1-D-meanBound T) ≤ h)
    (next : h+a+b*(h-meanBound T) ≤ (y:ℚ)+1+D) : y ≤ 18 := by
  by_contra! h19
  have hi : (19:ℚ) ≤ y := by exact_mod_cast (show 19 ≤ y by omega)
  unfold C exceptional meanBound T D at prev
  unfold meanBound T D a b at next
  linarith

/-- Two distinct labels from the same set of masks give t > 0.07. -/
theorem common_mean {i j : ℕ} {t x y : ℚ} (hij : i < j)
    (px : 0 ≤ x) (py : 0 ≤ y) (mass : x+y ≤ t)
    (first : (2-t)/3 ≤ x*((i:ℚ)-1+D))
    (second : (2-t)/3 ≤ y*((j:ℚ)-1+D))
    (small : t ≤ T → j ≤ 18) : T < t := by
  by_contra! h
  have u := small h
  have j18 : (j:ℚ) ≤ 18 := by exact_mod_cast u
  have i17 : (i:ℚ) ≤ 17 := by exact_mod_cast (show i ≤ 17 by omega)
  have e := mul_le_mul_of_nonneg_left j18 py
  have f := mul_le_mul_of_nonneg_left i17 px
  unfold T at h
  unfold D at first second
  linarith only [h,first,second,e,f,mass]

/-- Algebra of the singleton argument. The hypotheses isolate the
first-place estimate, the insertion bound and the deletion bound. -/
theorem singleton {t r H p S : ℚ}
    (pos : 0 < t) (first : t/(1+t) < r)
    (ins : (1+1/t)/2 ≤ H) (prob : r*S ≤ p) (del : H ≤ S+p*H) :
    1/3 < p := by
  have ep : 0 < 1+t := by linarith
  have hp : 0 < (1+1/t)/2 := by
    have := div_pos (by decide : (0:ℚ) < 1) pos
    linarith
  have hr := lt_trans (div_pos pos ep) first
  have product : 1/2 < r*H := by
    have eq : t/(1+t)*((1+1/t)/2) = 1/2 := by
      field_simp
      ring
    rw [← eq]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right first hp) (mul_le_mul_of_nonneg_left ins hr.le)
  by_contra! h
  linarith only [h,product,prob,mul_le_mul_of_nonneg_left del hr.le,
    mul_le_mul_of_nonneg_right h (mul_pos hr (hp.trans_le ins)).le]

end Aigner.Rank
