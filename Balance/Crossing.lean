module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Concavity

@[expose] public section
namespace Balance
open Step

def Sides (f g : Row) (m : ℕ) := ∀ r, 0 < dot (mask r m f f) g

theorem exact_mask (r m f i) : at0 (mask r m f f) i =
    if farther r m i then (num-den)*at0 f i else num*at0 f i := by
  by_cases h : i < List.length f
  · exact mask_at _ _ _ _ _ h
  · rw [at0_out (v:=mask ..) (by simp; omega), at0_out (v:=f) (by omega)]
    simp

theorem prev_mask (r m f i) : at0 (0::mask r m f f) i =
    if farther r (m+1) i then (num-den)*at0 (0::f) i else num*at0 (0::f) i := by
  cases i with
  | zero => simp
  | succ i => simp [exact_mask,farther]

theorem cross {f g : Row} {m j : ℕ} {s : Step}
    (h1 : Sides f (push s.dual g) m) (h2 : Sides (push s f) g j)
    (hf : 0 < f.length) (sz : g.length = (push s f).length) (pg : positive g) (r : Bool) :
    ∃ i, i < g.length ∧
      0 < (den-num) * at0 (push s (mask r m f f)) i +
        num * at0 (mask (!r) j (push s f) (push s f)) i := by
  by_contra! h
  have z : (den-num)*dot (push s (mask r m f f)) g ≤
      (-num)*dot (mask (!r) j (push s f) (push s f)) g := by
    apply dot_compare pg
    intro i hi
    linarith [h i hi]
  rw [dot_push _ _ _ (by simp [sz]) (by simpa)] at z
  have a := h1 r
  have b := h2 (!r)
  simp only [num,den] at z
  linarith

theorem crossing_right {f g : Row} {m j : ℕ} {s : Step}
    (h1 : Sides f (push s.dual g) m) (h2 : Sides (push s f) g j)
    (pf : positive f) (hf : 0 < f.length) (sz : g.length = (push s f).length)
    (pg : positive g) (h : m+1 ≤ j+s.left) :
    j+s.left=m+1 ∧ gap*at0 f (m+1) < num*at0 f m := by
  obtain ⟨i,hi,hz⟩ := cross h1 h2 hf sz pg true
  rw [push_at _ _ _ (by simpa [sz] using hi), exact_mask, prev_mask,exact_mask,
      push_at _ _ _ (by simpa [sz] using hi)] at hz
  have a := pf.prev (i+s.left)
  have b := pf.nonneg (i+s.left)
  simp only [farther,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,
    decide_eq_true_eq,num,den] at hz
  have key : i+s.left=m+1 ∧ i=j := by
    split_ifs at hz <;> omega
  rw [key.1,at0_cons_succ] at hz
  simp [key.2] at hz
  unfold gap num
  constructor <;> omega

theorem crossing_left {f g : Row} {m j : ℕ} {s : Step}
    (h1 : Sides f (push s.dual g) m) (h2 : Sides (push s f) g j)
    (pf : positive f) (hf : 0 < f.length) (sz : g.length = (push s f).length)
    (pg : positive g) (h : j+s.left ≤ m) :
    j+s.left=m ∧ gap*at0 (0::f) m < num*at0 f m := by
  obtain ⟨i,hi,hz⟩ := cross h1 h2 hf sz pg false
  rw [push_at _ _ _ (by simpa [sz] using hi), exact_mask, prev_mask,exact_mask,
      push_at _ _ _ (by simpa [sz] using hi)] at hz
  have a := pf.prev (i+s.left)
  have b := pf.nonneg (i+s.left)
  simp only [farther,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,
    decide_eq_true_eq,num,den] at hz
  have key : i+s.left=m ∧ i=j := by
    split_ifs at hz <;> omega
  rw [key.1] at hz
  simp [key.2] at hz
  unfold gap num
  constructor <;> omega
end Balance
