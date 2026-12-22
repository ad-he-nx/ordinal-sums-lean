module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Ordinal

@[expose] public section

/-! Of the three-point orders, exactly the two-element chain plus an
isolated element can be both indecomposable and covered by two chains. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

theorem Component.no_least {I J : Finset α} (c : Component I J)
    (size : 2 ≤ (J \ I).card) {x : α} (hx : x ∈ J \ I) :
    ¬∀ y ∈ J \ I, x ≤ y := by
  intro least
  obtain ⟨xj,xi⟩ := mem_sdiff.mp hx
  refine c.gap (insert x I) ?_ (ssubset_insert xi) ?_
  · intro a b ha hb
    rw [mem_insert] at ha hb
    rcases ha with rfl|aI
    · by_cases bJ : b ∈ J
      · exact least b (mem_sdiff.mpr ⟨bJ,fun t => hb (Or.inr t)⟩)
      exact c.right xj bJ
    exact c.left aI (fun t => hb (Or.inr t))
  apply proper_of_size (insert_subset xj c.strict.1)
  rw [card_sdiff_of_subset c.strict.1] at size
  rw [card_insert_of_notMem xi];omega

theorem Component.no_greatest {I J : Finset α} (c : Component I J)
    (size : 2 ≤ (J \ I).card) {x : α} (hx : x ∈ J \ I) :
    ¬∀ y ∈ J \ I, y ≤ x := by
  intro greatest
  obtain ⟨xj,xi⟩ := mem_sdiff.mp hx
  refine c.gap (J.erase x) ?_ ?_ (erase_ssubset xj)
  · intro a b ha hb
    obtain ⟨-,aj⟩ := mem_erase.mp ha
    by_cases bJ : b ∈ J
    · have eq : b=x := by by_contra ne;exact hb (mem_erase.mpr ⟨ne,bJ⟩)
      subst b
      by_cases ai : a ∈ I
      · exact c.left ai xi
      exact greatest a (mem_sdiff.mpr ⟨aj,ai⟩)
    exact c.right aj bJ
  apply proper_of_size
  · intro a ai
    exact mem_erase.mpr ⟨fun eq => xi (eq ▸ ai),c.strict.1 ai⟩
  rw [card_sdiff_of_subset c.strict.1] at size
  rw [card_erase_of_mem xj];omega

variable [Fintype α]

theorem Two.triple_pair {A D : Finset α} (ch : Two A) (size : D.card=3) :
    ∃ x y z, D={x,y,z} ∧ x<y := by
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := card_eq_three.mp size
  have pick : ∀ a b u : α, D={a,b,u} → a ≠ b → (a ≤ b ∨ b ≤ a) →
      ∃ i j k, D={i,j,k} ∧ i<j := by
    intro a b u h ne le
    rcases le with ab|ba
    · exact ⟨a,b,u,h,lt_of_le_of_ne ab ne⟩
    exact ⟨b,a,u,h.trans (insert_comm _ _ _),lt_of_le_of_ne ba ne.symm⟩
  have e1 : D={x,z,y} := by rw [eq];ext; simp [or_comm]
  have e2 : D={y,z,x} := by rw [eq];ext; simp [or_comm,or_left_comm]
  by_cases a : x ∈ A
  · by_cases b : y ∈ A
    · exact pick _ _ _ eq xy (ch.first a b)
    by_cases c : z ∈ A
    · exact pick _ _ _ e1 xz (ch.first a c)
    exact pick _ _ _ e2 yz (ch.second (mem_compl.mpr b) (mem_compl.mpr c))
  by_cases b : y ∈ A
  · by_cases c : z ∈ A
    · exact pick _ _ _ e2 yz (ch.first b c)
    exact pick _ _ _ e1 xz (ch.second (mem_compl.mpr a) (mem_compl.mpr c))
  exact pick _ _ _ eq xy (ch.second (mem_compl.mpr a) (mem_compl.mpr b))

theorem Component.three {I J A : Finset α} (c : Component I J)
    (ch : Two A) (size : (J \ I).card=3) : ETriple (J \ I) := by
  obtain ⟨x,y,z,d,xy⟩ := ch.triple_pair size
  have le : 2 ≤ (J \ I).card := by omega
  have a := c.no_least le (x:=x) (by simp [d])
  have b := c.no_greatest le (x:=y) (by simp [d])
  have u := c.no_least le (x:=z) (by simp [d])
  have v := c.no_greatest le (x:=z) (by simp [d])
  simp [d,xy.le] at a b u v
  exact ⟨x,y,z,d,xy,a,fun h => u h (h.trans xy.le),fun h => v (xy.le.trans h) h,b⟩

theorem Two.large_block {A : Finset α} (ch : Two A) (h : ¬ Pagoda α) :
    ∃ I J : Finset α, Component I J ∧ 2 ≤ J.card-I.card ∧ J.card-I.card ≠ 3 := by
  unfold Pagoda at h
  push Not at h
  obtain ⟨I,J,c,ne,no⟩ := h
  have a := card_lt_card c.strict
  have b := card_sdiff_of_subset c.strict.1
  exact ⟨I,J,c,by omega,fun eq => no (c.three ch (b.trans eq))⟩

end
end Balance
