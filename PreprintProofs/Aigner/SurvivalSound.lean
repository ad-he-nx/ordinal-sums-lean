module

public import PreprintProofs.Aigner.Survival

@[expose] public section

/-! Interpretation of the finite survival test in terms of actual
mean ranks. Its hypotheses state the numerical consequences of the
rank estimates used in §4. -/
namespace Aigner.Rank

lemma subinterval {t : ℚ} (lo : 7/100 ≤ t) (hi : t ≤ 1) :
    ∃ j : Fin 6, left j.val ≤ t ∧ t ≤ right j.val := by
  have limit : t ≤ left (5+1) := hi.trans (by decide +kernel)
  have ex : ∃ n : ℕ, t ≤ left (n+1) := ⟨5,limit⟩
  let j := Nat.find ex
  have le : j ≤ 5 := Nat.find_min' ex limit
  have he : t ≤ left (j+1) := Nat.find_spec ex
  refine ⟨⟨j,by omega⟩,?_,he⟩
  · change left j ≤ t
    by_cases zero : j = 0
    · rw [zero,show left 0 = 7/100 by decide +kernel]; exact lo
    have h := Nat.find_min ex (show j-1 < j by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
    exact (lt_of_not_ge h).le

lemma coeff {u : ℚ} (lo : 0 ≤ u) (hi : u ≤ 1) : 0 ≤ C (exceptional u) := by
  have e : exceptional u ≤ 1/3 := by
    unfold exceptional
    rw [div_le_iff₀ (by linarith : 0 < 3+3*u)]
    linarith
  exact div_nonneg (by linarith) (by linarith)

lemma ratio_mono {l t : ℚ} (hl : 0 ≤ l) (ht : l ≤ t) :
    0 ≤ runRatio l ∧ runRatio l ≤ runRatio t ∧ runRatio t ≤ 1 := by
  have lp : 0 < 1+l := by linarith
  have tp : 0 < 1+t := by linarith
  unfold runRatio
  refine ⟨div_nonneg hl lp.le, (div_le_div_iff₀ lp tp).mpr ?_, (div_le_iff₀ tp).mpr ?_⟩ <;>
    linarith

lemma term_mono {e f : ℚ} (_ep : 0 ≤ e) (hf : e ≤ f) (fu : f ≤ 1) (r : ℕ) :
    term e r ≤ term f r := by
  have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1-f)
    (by linarith : 1-f ≤ 1-e) r
  have hu := mul_le_mul (by linarith : 2-f ≤ 2-e) hp
    (pow_nonneg (by linarith) _) (by linarith)
  unfold term
  linarith only [hu]

theorem H_mono {l t : ℚ} (hl : 0 ≤ l) (ht : l ≤ t) :
    H (runRatio l) ≤ H (runRatio t) := by
  obtain ⟨e,le,u⟩ := ratio_mono hl ht
  have h := term_mono e le u
  unfold H
  linarith only [h 1,h 2,h 3,h 4,h 5]

/-- Necessary inequalities for the next label y with mask 3 or 5.
The intermediate rank X is the mean rank at y−1. -/
structure Transition (M B : ℚ) (i y : ℕ) (u v X : ℚ) : Prop where
  dx : ((y-1:ℕ):ℚ)-D ≤ X
  span : u+L (y-1-i:ℕ) ≤ X
  first : 8 < i → i < y-1 → u+a+b*(u-M)+L (y-1-i-1:ℕ) ≤ X
  dy : (y:ℚ)-D ≤ v
  gap : X+a+b*(v-M) ≤ v
  inv : X+1/3+C (if i=8 then 0 else B)*(X-M) ≤ v
  after : v+a+b*(v-M) ≤ (y:ℚ)+1+D

lemma Transition.lower {M B u v h X : ℚ} {i y : ℕ}
    (tr : Transition M B i y u v X) (cb : 0 ≤ C B) (lo : h ≤ u) :
    step M B i y h ≤ v := by
  have bound : prevBound M i y h ≤ X := by
    have h1 := tr.span
    have h2 := tr.first
    have basic := max_le tr.dx (show h+L (y-1-i:ℕ) ≤ X by linarith)
    unfold prevBound
    dsimp only
    split
    · rename_i h'
      have e := h2 h'.1 h'.2
      unfold b at e ⊢
      exact max_le basic (by linarith)
    · exact basic
  let A := prevBound M i y h
  have gap : (A+a-b*M)/(1-b) ≤ v := by
    rw [div_le_iff₀ (by decide +kernel : 0 < 1-b)]
    have e := tr.gap
    dsimp [A]
    unfold b at e ⊢
    linarith
  have cp : 0 ≤ C (if i=8 then 0 else B) := by
    split
    · decide +kernel
    · exact cb
  have inv : A+1/3+C (if i=8 then 0 else B)*(A-M) ≤ v :=
    by
      have ha : A ≤ X := bound
      have lt := mul_le_mul_of_nonneg_left (show A-M ≤ X-M by linarith) cp
      linarith only [tr.inv,ha,lt]
  exact max_le (max_le tr.dy gap) inv

lemma Transition.continue {M B u v h X : ℚ} {i y steps : ℕ}
    (tr : Transition M B i y u v X) (cb : 0 ≤ C B) (lo : h ≤ u)
    (lt : i < y) (hi : y+steps ≤ 29) (ok : trials M B (steps+1) i h = true) :
    trials M B steps y (step M B i y h) = true := by
  rw [trials,List.all_eq_true] at ok
  have mem : y ∈ List.range' (i+1) (29-steps-i) := by
    rw [List.mem_range']
    exact ⟨y-i-1,by omega,by omega⟩
  have e := ok _ mem
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with no | yes
  · have hy := tr.lower cb lo
    have hb := tr.after
    unfold b at no hb
    linarith only [hy,hb,no]
  · exact yes

theorem no_three {M B h h₈ v₁ v₂ v₃ X₁ X₂ X₃ : ℚ} {y₁ y₂ y₃ : ℕ}
    (test : trials M B 3 8 h = true) (cb : 0 ≤ C B) (bound : h ≤ h₈)
    (l : 8 < y₁) (m : y₁ < y₂) (n : y₂ < y₃) (u : y₃ ≤ 29)
    (one : Transition M B 8 y₁ h₈ v₁ X₁)
    (two : Transition M B y₁ y₂ v₁ v₂ X₂)
    (three : Transition M B y₂ y₃ v₂ v₃ X₃) : False := by
  have e := one.continue (steps:=2) cb bound l (by omega) test
  have b1 := one.lower cb bound
  have f := two.continue (steps:=1) cb b1 m (by omega) e
  have b2 := two.lower cb b1
  have g' := three.continue (steps:=0) cb b2 n (by omega) f
  simp only [trials,Bool.false_eq_true] at g'

end Aigner.Rank
