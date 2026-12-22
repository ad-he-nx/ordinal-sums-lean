module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Cut

@[expose] public section
namespace Balance
open Step

theorem dot_concat (f g x y : Row) (h : f.length=g.length) :
    dot (f++x) (g++y) = dot f g + dot x y := by
  induction f generalizing g with
  | nil =>
    have e : g=[] := List.length_eq_zero_iff.mp h.symm
    subst g; simp [dot]
  | cons a f ih =>
    cases g with
    | nil => simp at h
    | cons b g =>
      simp only [List.cons_append,dot]
      rw [ih _ (by simpa using h),add_assoc]

theorem dot_rev (f g : Row) (h : f.length=g.length) :
    dot f.reverse g.reverse = dot f g := by
  induction f generalizing g with
  | nil => simp [dot]
  | cons a f ih =>
    cases g with
    | nil => simp at h
    | cons b g =>
      have e : f.length=g.length := by simpa using h
      simp only [List.reverse_cons]
      rw [dot_concat _ _ _ _ (by simp [e]),ih _ e]
      simp [dot,add_comm]

theorem below_decomp (f g : Row) (i : ℕ) :
    dot f g = below f g i + dot (f.drop i) (g.drop i) := by
  unfold below
  induction i generalizing f g with
  | zero => simp [dot]
  | succ i ih =>
    cases f with
    | nil => simp [dot]
    | cons a f =>
      cases g with
      | nil => simp
      | cons b g =>
        simp only [List.drop_succ_cons,List.take_succ_cons,dot]
        linarith [ih f g]

theorem below_both (f g : Row) (i : ℕ) :
    below f g i = dot (f.take i) (g.take i) := by
  unfold below
  induction i generalizing f g with
  | zero => simp [dot]
  | succ i ih =>
    cases f <;> cases g <;> simp [dot]
    exact ih _ _

theorem below_reverse {f g : Row} (sz : f.length=g.length) (i : ℕ) :
    below f.reverse g.reverse i = dot f g - below f g (f.length-i) := by
  rw [below_both,List.take_reverse,List.take_reverse,← sz,dot_rev _ _ (by simp [sz])]
  linarith [below_decomp f g (f.length-i)]

theorem BalancedCut.swap {f g i} (h : BalancedCut (List.reverse f) (List.reverse g) i)
    (sz : List.length f = List.length g) : BalancedCut f g (f.length-i) := by
  unfold BalancedCut at h ⊢
  rw [List.length_reverse,dot_rev f g sz,below_reverse sz] at h
  rcases h with ⟨pos,lt,left,right⟩
  rw [sub_sub_cancel] at right
  exact ⟨by omega,by omega,right,left⟩

theorem mirror_invol (w : List Step) : (w.map mirror).map mirror=w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h : mirror (mirror s) = s := by cases s <;> rfl
    rw [List.map_cons,List.map_cons,ih,h]

theorem reflected_cut {w} (c : Corridor 2 w)
    (h : HasCut (w.map mirror) [1,1]) : HasCut w [1,1] := by
  obtain ⟨u,v,i,e,cut⟩ := h
  have eq : w = u.map mirror ++ v.map mirror := by
    rw [← mirror_invol w,e,List.map_append]
  have pf : positive [1,1] := pos_one.push U (by decide)
  rw [eq] at c
  have t := (Corridor.prefixPos (f:=[1,1]) c pf).2.suffixPos.1
  refine ⟨u.map mirror,v.map mirror,_,eq,BalancedCut.swap (i:=i) ?_ t.symm⟩
  have a : forward (u.map mirror) [1,1] = (forward u [1,1]).reverse :=
    mirror_forward u [1,1]
  have b : backward (v.map mirror) [1] = (backward v [1]).reverse :=
    mirror_backward v [1]
  rw [a,b,List.reverse_reverse,List.reverse_reverse]
  exact cut

theorem corridor_lower {w} (c : Corridor 2 w) (l : w ≠ [L,D]) (r : w ≠ [R,D]) :
    HasCut w [1,1] := by
  by_cases h : at0 (backward w [1]) 1 ≤ at0 (backward w [1]) 0
  · exact oriented_lower c l h
  apply reflected_cut c
  apply oriented_lower (mirror_corridor c)
  · intro he
    apply r
    rw [← mirror_invol w,he]
    rfl
  · have a : backward (w.map mirror) [1] = (backward w [1]).reverse :=
      mirror_backward w [1]
    rw [a]
    have e := c.suffixPos.1
    generalize backward w [1]=z at e h ⊢
    match z with
    | [x,y] => simpa using le_of_not_ge h
    | [] | [_] | _::_::_::_ => simp at e

theorem main_lower {w} (c : Corridor 2 w) (l : w ≠ [L,D]) (r : w ≠ [R,D]) :
    HasCut (U :: w) [1] := by
  obtain ⟨a,b,i,h,hc⟩ := corridor_lower c l r
  exact ⟨U::a,b,i,by rw [h];rfl,hc⟩
#print axioms main_lower
end Balance
