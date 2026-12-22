module

public import Independent.Children
public import Independent.Narrow

@[expose] public section

/-! Identification of the opening with the first three majority labels.
The obstruction is stated only for a pair of competing minima. -/
namespace Aigner.Majority
open Finset Runs Front
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

theorem first_indices (b : AtMost P (1/3)) (o : Opening x y z) (e : EqualStarts x y z) :
    index x = 1 ∧ index y = 2 ∧ index z = 3 := by
  have xy : wins x y := ⟨o.xy,e.two.le⟩
  have yz : wins y z := ⟨o.yz,e.oneThree.le⟩
  have nx : predecessors x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v h
    have vx := (mem_filter.mp h).2
    by_cases q : v = y
    · exact xy.opposite (q ▸ vx)
    exact vx.opposite (order_wins (o.successors e _ vx.1 q).1)
  have ny : predecessors y = {x} := by
    ext v
    rw [predecessors,mem_filter,mem_singleton]
    refine ⟨fun h => ?_,fun q => ⟨mem_univ _,q.symm ▸ xy⟩⟩
    by_contra vx
    have vz : v ≠ z := fun a => yz.opposite (a ▸ h.2)
    have hp := cmp_late o e ⟨v,vx,h.2.1,vz⟩ z
    rw [(delay_prob o e).2] at hp
    have cap : Rank.exceptional (t x y z) ≤ 1/3 := by
      unfold Rank.exceptional
      apply (div_le_iff₀ (by linarith [t_pos x y z] : 0 < 3+3*t x y z)).mpr
      linarith [t_le_one o e]
    exact h.2.opposite (trans b yz ⟨vz.symm,hp.trans cap⟩)
  have ix : index x = 1 := by simp [index,nx]
  have iy : index y = 2 := by simp [index,ny]
  exact ⟨ix,iy,opening_index b ix iy o e⟩

/-- Only the case in which a losing minimum is incomparable to two
mutually incomparable points still needs a structural hypothesis. -/
def Difficult (P : Type) [Fintype P] [PartialOrder P] : Prop :=
  ∃ x y : P, BottomPoint x ∧ BottomPoint y ∧ wins x y ∧ ¬ SideChain y

def FirstTwo (P : Type) [Fintype P] [PartialOrder P] : Prop :=
  ∃ x y : P, index x = 1 ∧ index y = 2 ∧ minima x y ∧
    ∀ u v, child x u → child x v → u = v

theorem recover (ne : Nonempty P) (no : ¬ ∃ x : P, ∀ v, x ≤ v)
    (b : AtMost P (1/3)) (branch : Difficult P → FirstTwo P) :
    ∃ x y z : P, index x = 1 ∧ index y = 2 ∧ index z = 3 ∧ Opening x y z := by
  obtain ⟨x,y,mx,my,xy,p⟩ := pair_of_minima ne no b
  by_cases chain : SideChain y
  · obtain ⟨z,o,e⟩ := Front.opening mx my xy chain p b
    obtain ⟨i,j,k⟩ := first_indices b o e
    exact ⟨x,y,z,i,j,k,o⟩
  obtain ⟨a,c,i,j,m,u⟩ := branch ⟨x,y,mx,my,⟨xy,p⟩,chain⟩
  obtain ⟨z,k,o,_⟩ := single_child b i j m u
  exact ⟨a,c,z,i,j,k,o⟩

end Aigner.Majority

