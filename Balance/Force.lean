module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Root
public import Balance.Loop

@[expose] public section

namespace Balance
open Step

def Stable (f : Row) : Prop :=
  f.length = 2 ∧ 536 * at0 f 0 ≤ 1000 * at0 f 1 ∧ 1000 * at0 f 1 ≤ 538 * at0 f 0

def small (g : Row) : Prop := 50 * at0 g 1 < 37 * at0 g 0

def Quad (x y : ℤ) : ℤ := 8*y^2+9*x*y-11*x^2

theorem fits_first {g : Row} (h : at0 g 1 * den < num * (at0 g 0 + at0 g 1))
    (sz : g.length = 2) : Fits first [1,1] g 0 := by
  refine ⟨rfl,rfl,rfl,⟨1,1,by decide,by decide,fun i => ⟨le_rfl,le_rfl⟩⟩,?_⟩
  intro a ha
  simp only [first,List.mem_singleton] at ha
  subst a
  refine ⟨rfl,?_⟩
  match g with
  | [] => simp at sz
  | [_] => simp at sz
  | x::y::xs =>
    simp [dot] at h ⊢
    nlinarith

theorem fits_loop {f g : Row} (h : Stable f) (hpos : positive f) (hg : finish g)
    (t : small g) : Fits cycleBox f g 0 := by
  obtain ⟨len,h1,h2⟩ := h
  obtain ⟨lg,h3⟩ := hg
  have hp := hpos 0 (by omega)
  refine ⟨len.symm,len.symm,rfl,⟨at0 f 0,1000,hp,by decide,?_⟩,?_⟩
  · intro i
    match i with
    | 0 => simp [cycleBox,mul_comm]
    | 1 => simp [cycleBox,mul_comm (at0 f 0)]; exact ⟨h1,h2⟩
    | n+2 =>
      rw [at0_out (v:=f) (i:=n+2) (by omega),at0_out (v:=cycleBox.lo) (by simp [cycleBox]),
          at0_out (v:=cycleBox.hi) (by simp [cycleBox])]
      simp
  · intro a ha
    match g with
    | [] => simp at lg
    | [_] => simp at lg
    | x::y::xs =>
      simp [cycleBox] at ha
      simp [pastGate,small] at h3 t
      rcases ha with rfl|rfl <;> simp [dot,len] <;> omega

theorem cycle_forward {f : Row} (h : Stable f) : Stable (forward Q f) := by
  match f with
  | [x,y] =>
    simp [Stable,Q,forward,push,pairwiseSum] at h ⊢
    omega
  | [] | [_] | _::_::_::_ => simp [Stable] at h

theorem cycle_backward {g : Row} (len : g.length = 2) :
    Quad (at0 (backward Q g) 0) (at0 (backward Q g) 1) = 18 * Quad (at0 g 0) (at0 g 1) := by
  match g with
  | [x,y] => simp [Q,Quad,backward,Step.dual,push,pairwiseSum]; ring
  | [] | [_] | _::_::_::_ => simp at len

theorem quad_small {f g : Row} (hw : Good f g 0) (hg : finish g)
    (hq : Quad (at0 g 0) (at0 g 1) ≤ 0) : small g := by
  have x := hw.posG 0 (by rw [hg.1]; decide)
  have y := hw.posG 1 (by rw [hg.1]; decide)
  unfold Quad at hq
  unfold small
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_right h x.le
  have h2 := mul_le_mul_of_nonneg_right h y.le
  nlinarith [mul_pos x x]

theorem forceLoop {w f g} (hw : Trail w f g 0) (hf : Stable f)
    (hg : finish g) (t : small g) :
    ∃ r z, w = Q ++ r ∧ g = backward Q z ∧ Trail r (forward Q f) z 0 ∧ finish z := by
  have ret := sound checkedLoop (fits_loop hf hw.good.posF hg t) hw
  rcases ret with h|⟨u,r,z,eq,p⟩
  · contradiction
  · cases eq; exact ⟨r,z,p⟩

theorem escape {w f g} (hw : Trail w f g 0) (hf : Stable f) (hg : finish g) :
    0 < Quad (at0 g 0) (at0 g 1) := by
  by_contra! h
  obtain ⟨r,z,rfl,rfl,tail,hz⟩ := forceLoop hw hf hg (quad_small hw.good hg h)
  have key := escape tail (cycle_forward hf) hz
  rw [cycle_backward hz.1] at h
  omega
termination_by w.length
decreasing_by subst_vars; simp [Q]; omega

theorem forceRoot {w g} (hw : Trail w [1,1] g 0) (hne : w ≠ [L,D]) :
    ∃ r z, w = cap ++ r ∧ g = backward cap z ∧ Trail r (forward cap [1,1]) z 0 ∧ finish z := by
  have k := hw.good
  have sz : g.length = 2 := k.size
  have p : at0 g 1 * den < num * (at0 g 0 + at0 g 1) := by
    have r := k.sides true
    have eq : mask true 0 [1,1] [1,1] = [num,num-den] := by decide
    rw [eq] at r
    match g with
    | [] => simp at sz
    | [_] => simp at sz
    | x::y::xs =>
      simp [dot] at r ⊢
      nlinarith
  have ret := sound checkedRoot (fits_first p sz) hw
  rcases ret with e|⟨u,r,z,eq,q⟩
  · exact (hne (Option.some.inj e.symm)).elim
  · cases eq; exact ⟨r,z,q⟩

theorem startStable : Stable (forward cap [1,1]) := by
  have e : forward cap [1,1] = [26680572,14339376] := by decide +kernel
  rw [e]
  unfold Stable
  decide

theorem lowerTrail {w g} (hw : Trail w [1,1] g 0) (hne : w ≠ [L,D]) :
    ∃ z, g = backward cap z ∧ z.length = 2 ∧ 0 < at0 z 0 ∧
      0 < Quad (at0 z 0) (at0 z 1) := by
  obtain ⟨_,z,_,e,h,k⟩ := forceRoot hw hne
  exact ⟨z,e,k.1,h.good.posG 0 (by rw [k.1]; decide),escape h startStable k⟩
#print axioms lowerTrail
end Balance
