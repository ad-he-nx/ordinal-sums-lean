module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Constant

@[expose] public section
namespace Balance
open Step

theorem Corridor.prefixPos {u v f} (c : Corridor (List.length f) (u++v)) (pf : positive f) :
    positive (forward u f) ∧ Corridor (forward u f).length v := by
  induction u generalizing f with
  | nil => exact ⟨pf,c⟩
  | cons s u ih =>
    rw [List.cons_append,Corridor] at c
    exact ih (f:=push s f) (by simpa using c.2) (pf.push s (by omega))

theorem Corridor.suffixPos {w n} (c : Corridor n w) :
    (backward w [1]).length = n ∧ positive (backward w [1]) ∧ 0 < n := by
  induction w generalizing n with
  | nil =>
    have e : n=1 := c
    exact ⟨e.symm,pos_one,by omega⟩
  | cons s w ih =>
    rw [Corridor] at c
    obtain ⟨h,pg,len⟩ := ih c.2
    refine ⟨?_,pg.push s.dual (by omega),by omega⟩
    cases s <;> simp [Step.dual,Step.left,Step.right] at h ⊢ <;> omega

def HasCut (w : List Step) (f : Row) : Prop :=
  ∃ u v i, w=u++v ∧ BalancedCut (forward u f) (backward v [1]) i

theorem no_cut_sparse {w f} (c : Corridor (List.length f) w) (pf : positive f)
    (h : ¬ HasCut w f) : AllSparse w f := by
  intro u v hw i hi hlen
  subst w
  obtain ⟨p,r⟩ := c.prefixPos pf
  obtain ⟨sz,gpos,len⟩ := r.suffixPos
  by_contra! bad
  have tot := positive_dot p gpos len sz
  exact h ⟨u,v,i,rfl,hi,hlen, frac_strict tot bad.1,frac_strict tot bad.2⟩

theorem oriented_lower {w} (c : Corridor 2 w) (hne : w ≠ [L,D])
    (ord : at0 (backward w [1]) 1 ≤ at0 (backward w [1]) 0) : HasCut w [1,1] := by
  by_contra h
  have pf : positive [1,1] := pos_one.push U (by decide)
  have sp := no_cut_sparse (f:=[1,1]) c pf h
  obtain ⟨x,y,hx,hy,hq,hb,ht⟩ := count_lower c sp hne ord
  have b := endpoint_strict hx hy hq
  rw [← ht,← hb] at b
  apply h
  refine ⟨[],w,1,rfl,by decide,by decide,?_,?_⟩
  · change lam * (dot [1,1] (backward w [1]):ℝ) < (below [1,1] (backward w [1]) 1 : ℝ)
    have key : below [1,1] (backward w [1]) 1 = at0 (backward w [1]) 0 := by
      generalize backward w [1]=g
      cases g <;> simp [below,dot]
    rw [key]
    exact lt_of_lt_of_le b (by exact_mod_cast ord)
  · change lam * (dot [1,1] (backward w [1]):ℝ) <
        ((dot [1,1] (backward w [1]) - below [1,1] (backward w [1]) 1:ℤ):ℝ)
    have key : dot [1,1] (backward w [1]) - below [1,1] (backward w [1]) 1 =
        at0 (backward w [1]) 1 := by
      generalize backward w [1]=g
      match g with
      | [] => simp [below,dot]
      | [_] => simp [below,dot]
      | _::_::_ => simp [below,dot]
    rwa [key]

def mirror : Step → Step
  | L => R
  | R => L
  | U => U
  | D => D

theorem mirror_dual (s : Step) : (mirror s).dual = mirror s.dual := by cases s <;> rfl

theorem pair_extend (x : Row) (a b : ℤ) :
    pairwiseSum (x++[a,b]) = pairwiseSum (x++[a]) ++ [a+b] := by
  induction x with
  | nil => rfl
  | cons c l ih =>
    cases l with
    | nil => rfl
    | cons d l =>
      exact congrArg (List.cons (c+d)) ih

theorem pair_reverse (v : Row) : pairwiseSum v.reverse = (pairwiseSum v).reverse := by
  induction v with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc,pairwiseSum,List.reverse_cons]
      rw [List.reverse_cons] at ih
      change pairwiseSum (l.reverse++[b,a]) = _
      rw [pair_extend,ih,add_comm b]

theorem mirror_push (s : Step) (v : Row) : push (mirror s) v.reverse = (push s v).reverse := by
  cases s <;> simp [mirror,push,← pair_reverse]

theorem mirror_forward (w : List Step) (v : Row) :
    forward (w.map mirror) v.reverse = (forward w v).reverse := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => simp [mirror_push,ih]

theorem mirror_backward (w : List Step) (v : Row) :
    backward (w.map mirror) v.reverse = (backward w v).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [mirror_dual,ih,mirror_push]

theorem mirror_corridor {n w} (c : Corridor n w) : Corridor n (w.map mirror) := by
  induction w generalizing n with
  | nil => exact c
  | cons a w ih =>
    rw [Corridor] at c
    rw [List.map_cons,Corridor]
    exact ⟨c.1,by cases a <;> simpa [mirror,Step.left,Step.right] using ih c.2⟩
end Balance
