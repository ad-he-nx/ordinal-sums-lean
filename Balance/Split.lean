module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Extensions

@[expose] public section

namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

theorem concat_ext {I T J : Finset α} {x y : List α}
    (a : I ⊆ T) (b : T ⊆ J) (dt : Down T) (hx : x ∈ Ext (T \ I)) (hy : y ∈ Ext (J \ T)) :
    x++y ∈ Ext (J \ I) ∧ stage I T.card (x++y) = T := by
  constructor
  · refine mem_ext.mpr ⟨List.pairwise_append.mpr ⟨(mem_ext.mp hx).1,(mem_ext.mp hy).1,?_⟩,?_⟩
    · intro i hi j hj ji
      exact (mem_sdiff.mp ((ext_elements hy j).mp hj)).2
        (dt ji (mem_sdiff.mp ((ext_elements hx i).mp hi)).1)
    · rw [List.toFinset_append,(mem_ext.mp hx).2,(mem_ext.mp hy).2]
      ext i
      simp only [mem_union,mem_sdiff]
      have a1 : i ∈ I → i ∈ T := @a i
      have b1 : i ∈ T → i ∈ J := @b i
      tauto
  · unfold stage
    rw [←card_sdiff_of_subset a, ←ext_size hx, List.take_left,(mem_ext.mp hx).2,
        union_sdiff_of_subset a]

theorem split_ext {I T J : Finset α} {l : List α}
    (h : l ∈ Ext (J \ I)) (t : stage I T.card l=T) :
    l.take (T.card-I.card) ∈ Ext (T \ I) ∧ l.drop (T.card-I.card) ∈ Ext (J \ T) := by
  let x := l.take (T.card-I.card)
  let y := l.drop (T.card-I.card)
  have e : x++y=l := List.take_append_drop ..
  have ol := (mem_ext.mp h).1
  rw [←e,OrderList,List.pairwise_append] at ol
  have part : ∀ z, z ∈ x ∨ z ∈ y ↔ z ∈ J ∧ z ∉ I := by
    intro z
    rw [←List.mem_append,e,ext_elements h,mem_sdiff]
  have p : ∀ z, z ∈ T ↔ z ∈ I ∨ z ∈ x := by
    intro z
    have use : I ∪ x.toFinset = T := t
    rw [←use,mem_union,List.mem_toFinset]
  have sep : ∀ z, z ∈ x → z ∉ y := by
    intro z zx zy
    exact ol.2.2 z zx z zy le_rfl
  change x ∈ Ext (T \ I) ∧ y ∈ Ext (J \ T)
  refine ⟨mem_ext.mpr ⟨ol.1,?_⟩,mem_ext.mpr ⟨ol.2.1,?_⟩⟩
  · ext z
    rw [List.mem_toFinset,mem_sdiff,p]
    have a := part z
    tauto
  · ext z
    rw [List.mem_toFinset,mem_sdiff,p]
    have a := part z
    have b := sep z
    tauto

def via (I T J : Finset α) := (Ext (J \ I)).filter fun l => stage I T.card l=T

theorem E_split {I T J : Finset α} (a : I ⊆ T) (b : T ⊆ J) (dt : Down T) :
    (↑(via I T J).card : ℤ) = E (T \ I) * E (J \ T) := by
  unfold E
  rw [←Nat.cast_mul,←card_product]
  congr 1
  symm
  refine card_bij' (fun z _ => z.1++z.2)
    (fun l _ => (l.take (T.card-I.card),l.drop (T.card-I.card))) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    unfold via
    rw [mem_filter]
    exact concat_ext a b dt hx hy
  · intro l hl
    obtain ⟨h,t⟩ := mem_filter.mp hl
    rw [mem_product]
    exact split_ext h t
  · rintro ⟨x,y⟩ hz
    have hx := (mem_product.mp hz).1
    change (List.take (T.card-I.card) (x++y),List.drop (T.card-I.card) (x++y)) = (x,y)
    have len : x.length=T.card-I.card := (ext_size hx).trans (card_sdiff_of_subset a)
    rw [←len,List.take_left,List.drop_left]
  · intro l _
    exact List.take_append_drop ..

theorem E_layer {I J : Finset α} (k : ℕ) (sub : I ⊆ J) (di : Down I) (dj : Down J)
    (lo : I.card ≤ k) (hi : k ≤ J.card)
    (S : Finset (Finset α)) (spec : ∀ T, T ∈ S ↔ I ⊆ T ∧ T ⊆ J ∧ T.card=k ∧ Down T) :
    E (J \ I) = ∑ T ∈ S, E (T \ I) * E (J \ T) := by
  have all : ∀ l ∈ Ext (J \ I), stage I k l ∈ S :=
    fun l hl => (spec _).mpr (stage_bounds hl sub di dj lo hi)
  have e := Finset.sum_fiberwise_of_maps_to all (fun _ => (1:ℤ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  unfold E at *
  rw [←e]
  refine Finset.sum_congr rfl ?_
  intro T ht
  obtain ⟨a,b,c,d⟩ := (spec _).mp ht
  rw [←c]
  exact E_split a b d
end
end Balance
