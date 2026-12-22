module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Endpoint

@[expose] public section

/-! The precise minority comparison at the first two-person layer. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

open Step
def startTail := L::opening

theorem first_dot (x y : ℤ) :
    (backward startTail [x,y]).length=2 ∧
    dot [1,1] (backward startTail [x,y]) = 391716*x+274344*y ∧
    dot [1,1] (backward startTail [x,y]) - below [1,1] (backward startTail [x,y]) 1 =
      136647*x+95703*y := by
  have a : forward startTail [1,1] = seedRow := by
    have a := P_counts
    rw [P_shape,fwd_cons,show push U [1]=[1,1] by decide] at a
    exact a
  have b : forward startTail [0,1] = seedRow₂ := P_minority
  have p := duality (w:=startTail) (f:=[1,1]) (g:=[x,y]) P_align
  have q := (duality (w:=startTail) (f:=[0,1]) (g:=[x,y]) P_align).2
  rw [a] at p;rw [b] at q
  have eq : ∀ g : Row, dot [1,1] g - below [1,1] g 1 = dot [0,1] g := by
    intro g
    match g with
    | [] => simp [dot,below]
    | _::_ => simp [dot,below]
  rw [eq,←p.2,←q]
  exact ⟨p.1,by simp [seedRow,dot],by simp [seedRow₂,dot]⟩

theorem first_formula {x y : ℤ} (xp : 0 < x) (yp : 0 < y) :
    H (ratio [x,y]) * (↑(391716*x+274344*y:ℤ):ℝ) = (↑(136647*x+95703*y:ℤ):ℝ) := by
  have a : (0:ℝ) < x := by exact_mod_cast xp
  have b : (0:ℝ) < y := by exact_mod_cast yp
  simp only [H,ratio,at0_cons_succ,at0_cons_zero]
  push_cast
  field_simp

theorem first_ok {g} (h : Window 738 739 g) :
    AtMost (H (ratio g)) [1,1] (backward startTail g) := by
  obtain ⟨x,y,rfl,xp,l,r⟩ := h
  obtain ⟨len,tot,mi⟩ := first_dot x y
  refine ⟨len.symm,?_⟩
  rintro _ i ⟨a,b,-,lt⟩
  have z : i=1 := by simp at b;omega
  rw [z,mi,tot,first_formula xp (by omega)] at lt
  exact (lt_irrefl _) lt

theorem first_over {g} (h : Window 738 739 g) {d : ℝ} (hd : d < H (ratio g)) :
    Over d [1,1] (backward startTail g) 1 := by
  obtain ⟨x,y,rfl,xp,l,r⟩ := h
  obtain ⟨-,tot,mi⟩ := first_dot x y
  have yp : 0 < y := by omega
  have pos : (0:ℝ) < ↑(391716*x+274344*y:ℤ) := by exact_mod_cast
    (show 0 < 391716*x+274344*y by omega)
  have key := mul_lt_mul_of_pos_right hd pos
  rw [first_formula xp yp] at key
  have other : (136647:ℤ)*x+95703*y ≤ below [1,1] (backward startTail [x,y]) 1 := by
    rw [tot] at mi;omega
  refine ⟨by decide,by decide,?_,?_⟩
  · rw [tot];exact key.trans_le (by exact_mod_cast other)
  rw [mi,tot];exact key

theorem one_ok {g : Row} {d : ℝ} (h : g.length=2) :
    AtMost d [1] (push U.dual g) := by
  refine ⟨by simp [Step.dual,h,Step.left,Step.right],?_⟩
  rintro _ i ⟨p,q,-⟩
  simp at q;omega

theorem P_ok {g} (h : Window 738 739 g) (e : lam ≤ H (ratio g)) :
    Limited (H (ratio g)) P [1] g := by
  have s : (backward startTail g).length = 2 := by
    obtain ⟨x,y,rfl,-⟩ := h
    exact (first_dot x y).1
  rw [P_shape]
  refine Limited.cons (s:=U) (w:=L::opening) (g:=g) (f:=[1]) ?_ ?_
  · rw [back_cons]
    exact one_ok (g:=backward startTail g) s
  rw [show push U [1]=[1,1] by decide]
  refine Limited.cons (s:=L) (w:=opening) (g:=g) (f:=[1,1]) ?_ ?_
  · exact first_ok h
  rw [show push L [1,1]=[1,2] by decide]
  exact (rectangle_sound (mix_self [1,2]) (h.mix (by decide)) p_test).mono e

end
end Balance
