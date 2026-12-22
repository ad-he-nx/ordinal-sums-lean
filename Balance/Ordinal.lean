module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Steps

@[expose] public section

/-! Consecutive ordinal cuts isolate a component.  This describes
pagodas intrinsically, without a choice of either chain. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

def OrdinalCut (I : Finset α) : Prop := ∀ ⦃x y⦄, x ∈ I → y ∉ I → x ≤ y

structure Component (I J : Finset α) : Prop where
  left : OrdinalCut I
  right : OrdinalCut J
  strict : I ⊂ J
  gap : ∀ S, OrdinalCut S → I ⊂ S → S ⊂ J → False

def ETriple (D : Finset α) : Prop :=
  ∃ x y z, D={x,y,z} ∧ x < y ∧ ¬x ≤ z ∧ ¬z ≤ x ∧ ¬y ≤ z ∧ ¬z ≤ y

/-- Every indecomposable piece is a singleton or a two-element chain
disjoint from one point. -/
def Pagoda (α : Type*) [PartialOrder α] [DecidableEq α] : Prop :=
  ∀ I J : Finset α, Component I J → (J \ I).card=1 ∨ ETriple (J \ I)

omit [Fintype α] in
theorem ETriple.size {D : Finset α} (h : ETriple D) : D.card=3 := by
  obtain ⟨x,y,z,e,xy,xz,-,yz,-⟩ := h
  exact card_eq_three.mpr ⟨x,y,z,xy.ne,fun eq => xz eq.le,fun eq => yz eq.le,e⟩

omit [DecidableEq α] [Fintype α] in
theorem cut_empty : OrdinalCut (∅ : Finset α) := by simp [OrdinalCut]
omit [DecidableEq α] in
theorem cut_all : OrdinalCut (univ : Finset α) := by simp [OrdinalCut]

omit [Fintype α] in
theorem OrdinalCut.down {I : Finset α} (h : OrdinalCut I) : Down I := by
  intro x y xy yi
  by_contra n
  exact n ((le_antisymm (h yi n) xy) ▸ yi)

omit [PartialOrder α] [DecidableEq α] [Fintype α] in
theorem proper_of_size {I J : Finset α} (s : I ⊆ J) (h : I.card < J.card) : I ⊂ J :=
  ⟨s,fun a => (not_lt_of_ge (card_le_card a)) h⟩

omit [Fintype α] in
theorem OrdinalCut.sub {I S : Finset α} (h : OrdinalCut I) (ds : Down S)
    (le : I.card ≤ S.card) : I ⊆ S := by
  intro x xi
  by_contra nx
  have sub : S ⊆ I := by
    intro y ys
    by_contra yn
    exact nx (ds (h xi yn) ys)
  exact (not_lt_of_ge le) (card_lt_card ⟨sub,fun a => nx (a xi)⟩)

theorem OrdinalCut.ident {I S : Finset α} (h : OrdinalCut I) (s : S ∈ levels I.card) :
    S=I := by
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  exact (eq_of_subset_of_card_le (h.sub ds cs.ge) cs.le).symm

theorem OrdinalCut.thin {I : Finset α} (h : OrdinalCut I) (A : Finset α) :
    spanR A I.card=1 := by
  obtain ⟨S,s,rs⟩ := lo_attain A (card_le_univ I)
  obtain ⟨T,t,rt⟩ := hi_attain A (card_le_univ I)
  rw [spanR,←rs,←rt,h.ident s,h.ident t]
  omega

theorem Two.cut_at {A : Finset α} (ch : Two A) {k : ℕ} (hk : k ≤ Fintype.card α)
    (thin : spanR A k ≤ 1) : ∃ S : Finset α, S.card=k ∧ OrdinalCut S := by
  obtain ⟨S,s,rs⟩ := lo_attain A hk
  refine ⟨S,(mem_levels.mp s).1,?_⟩
  intro a b ha hb
  by_contra n
  obtain ⟨T,t,ne⟩ := other_of_witness s ⟨a,ha,b,hb,n⟩
  have e := in_range A t
  unfold spanR at thin
  exact ne (ch.ident t s (by omega))

theorem Component.wide {I J A : Finset α} (c : Component I J) (ch : Two A)
    {k : ℕ} (a : I.card < k) (b : k < J.card) : 2 ≤ spanR A k := by
  by_contra! h
  obtain ⟨S,cs,s⟩ := ch.cut_at (b.le.trans (card_le_univ J)) (by omega)
  exact c.gap S s (proper_of_size (c.left.sub s.down (by omega)) (by omega))
    (proper_of_size (s.sub c.right.down (by omega)) (by omega))

theorem Indecomp.component (ind : Indecomp α) (n : 0 < Fintype.card α) :
    Component ∅ (univ : Finset α) := by
  refine ⟨cut_empty,cut_all,proper_of_size (empty_subset _) (by simpa),?_⟩
  intro S s l r
  have p := card_lt_card l
  have q := card_lt_card r
  obtain ⟨x,hx,y,hy,no⟩ := ind S s.down (card_pos.mp (by omega)) (by
    intro e;rw [e] at q;omega)
  exact no (s hx hy)

theorem Indecomp.nonpagoda (ind : Indecomp α) (n : 4 ≤ Fintype.card α) :
    ¬Pagoda α := by
  intro h
  rcases h _ _ (ind.component (by omega)) with s|t
  · simp at s;omega
  have s := t.size
  simp at s;omega

end
end Balance
