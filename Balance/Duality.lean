module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Median
public import Balance.Force

@[expose] public section

namespace Balance
open Step

def aligned : ℕ → List Step → ℕ → Bool
  | n, [], k => decide (n=k)
  | n, s::w, k => decide (0<n) && aligned (n+s.right-s.left) w k

theorem Corridor.align {w n} (h : Corridor n w) : aligned n w 1 = true := by
  induction w generalizing n with
  | nil => simp [aligned,show n=1 from h]
  | cons s w ih =>
    rw [Corridor] at h
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by omega,ih h.2⟩

theorem duality {w f g} (a : aligned (List.length f) w (List.length g) = true) :
    (backward w g).length = f.length ∧ dot (forward w f) g = dot f (backward w g) := by
  induction w generalizing f with
  | nil => simp [aligned] at a; exact ⟨a.symm,rfl⟩
  | cons s w ih =>
    simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨len,dp⟩ := ih (f:=push s f) (by simpa using a.2)
    exact ⟨dual_width len a.1,dp.trans (dot_push _ _ _ len a.1)⟩

theorem cap_counts {z : Row} (sz : z.length = 2) :
    at0 (backward cap z) 1 = 9307314 * at0 z 0 + 5002182 * at0 z 1 ∧
    dot [1,1] (backward cap z) = 26680572 * at0 z 0 + 14339376 * at0 z 1 := by
  have a : aligned 2 cap 2 = true := by decide +kernel
  have l : forward cap [1,1] = [26680572,14339376] := by decide +kernel
  have h : forward cap [0,1] = [9307314,5002182] := by decide +kernel
  have e : ∀ (x y : ℤ) (g : Row), dot [x,y] g = x*at0 g 0 + y*at0 g 1 := by
    intro x y g
    match g with
    | [] => simp [dot]
    | [_] => simp [dot]
    | _::_::_ => simp [dot]
  have t := (duality (w:=cap) (f:=[0,1]) (g:=z) (by rw [sz];exact a)).2
  have s := (duality (w:=cap) (f:=[1,1]) (g:=z) (by rw [sz];exact a)).2
  rw [h,e,e,zero_mul,one_mul,zero_add] at t
  rw [l,e] at s
  exact ⟨t.symm,s.symm⟩

theorem oriented {w} (c : Corridor 2 w) (sp : AllSparse w [1,1])
    (ord : at0 (backward w [1]) 1 ≤ at0 (backward w [1]) 0) :
    Trail w [1,1] (backward w [1]) 0 := by
  have pf : positive [1,1] := pos_one.push U (by decide)
  have lc : LC [1,1] := lc_one.push pos_one U
  obtain ⟨m,hw⟩ := sparse_trail (f:=[1,1]) (w:=w) c pf lc sp
  have h := hw.good
  have hm : m < 2 := h.member
  have e : m=0 := by
    by_contra! hn
    have mass := h.sides false
    rw [show m=1 by omega] at mass
    have eq : mask false 1 [1,1] [1,1] = [num-den,num] := by decide
    rw [eq] at mass
    have hp := h.posG 0 (by rw [h.size]; decide)
    generalize backward w [1]=g at hp mass ord
    cases g with
    | nil => simp [dot] at mass
    | cons a t =>
      cases t with
      | nil => simp [dot,num,den] at mass hp;omega
      | cons b u => simp [dot,num,den] at mass hp ord;omega
  rwa [e] at hw

theorem count_lower {w} (c : Corridor 2 w) (sp : AllSparse w [1,1]) (hne : w ≠ [L,D])
    (ord : at0 (backward w [1]) 1 ≤ at0 (backward w [1]) 0) :
    ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ 0 < Quad x y ∧
      at0 (backward w [1]) 1 = 9307314*x+5002182*y ∧
      dot [1,1] (backward w [1]) = 26680572*x+14339376*y := by
  obtain ⟨r,z,_,e,t,k⟩ := forceRoot (oriented c sp ord) hne
  rw [e]
  exact ⟨at0 z 0, at0 z 1, t.good.posG 0 (by rw [k.1]; decide),
    t.good.posG 1 (by rw [k.1]; decide), escape t startStable k, cap_counts k.1⟩
#print axioms count_lower
end Balance
