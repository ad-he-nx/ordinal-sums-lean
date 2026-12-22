module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Permutation
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A linear extension of a finite set is a list of its elements in which
no later entry precedes or equals an earlier one. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α]

def Down (S : Finset α) : Prop := ∀ ⦃x y⦄, x ≤ y → y ∈ S → x ∈ S

def OrderList (l : List α) : Prop := l.Pairwise (fun x y => ¬ y ≤ x)

def Ext (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset.filter OrderList

def E (S : Finset α) : ℤ := (Ext S).card

omit [DecidableEq α] in
theorem OrderList.nodup {l : List α} (h : OrderList l) : l.Nodup :=
  List.Pairwise.imp (by intro a b r eq; subst b; exact r le_rfl) h

theorem mem_ext {S : Finset α} {l : List α} :
    l ∈ Ext S ↔ OrderList l ∧ l.toFinset=S := by
  simp only [Ext,mem_filter,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨h,p⟩
    refine ⟨p,?_⟩
    ext a
    rw [List.mem_toFinset,h.mem_iff,mem_toList]
  · rintro ⟨p,rfl⟩
    refine ⟨(List.perm_ext_iff_of_nodup p.nodup (nodup_toList _)).mpr ?_,p⟩
    simp

theorem ext_size {S : Finset α} {l : List α} (h : l ∈ Ext S) : l.length=S.card := by
  obtain ⟨p,e⟩ := mem_ext.mp h
  rw [←e, List.toFinset_card_of_nodup p.nodup]

theorem ext_elements {S : Finset α} {l : List α} (h : l ∈ Ext S) (x : α) :
    x ∈ l ↔ x ∈ S := by rw [← List.mem_toFinset,(mem_ext.mp h).2]

@[simp] theorem ext_empty : Ext (∅ : Finset α) = {[]} := by
  ext l
  cases l <;> simp [mem_ext,OrderList]

@[simp] theorem E_empty : E (∅ : Finset α) = 1 := by simp [E]

theorem ext_one {S : Finset α} (h : S.card=1) : E S = 1 := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp h
  have t : Ext {a} = {[a]} := by
    ext l
    rw [mem_singleton]
    constructor
    · intro hl
      have r : l.length=1 := (ext_size hl).trans (card_singleton a)
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp r
      have e := (mem_ext.mp hl).2
      simpa using e
    · rintro rfl
      simp [mem_ext,OrderList]
  simp [E,t]

theorem ext_nonempty (S : Finset α) : (Ext S).Nonempty := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · simp
    obtain ⟨a,ha,hm⟩ := Finset.exists_minimal h
    obtain ⟨l,hl⟩ := ih (S.erase a) (erase_ssubset ha)
    refine ⟨a::l,mem_ext.mpr ⟨List.pairwise_cons.mpr ⟨?_,(mem_ext.mp hl).1⟩,?_⟩⟩
    · intro x hx le
      obtain ⟨ne,mem⟩ := mem_erase.mp ((ext_elements hl x).mp hx)
      exact ne (le_antisymm le (hm mem le))
    · rw [List.toFinset_cons,(mem_ext.mp hl).2,insert_erase ha]

theorem E_pos (S : Finset α) : 0 < E S := by
  have z := card_pos.mpr (ext_nonempty S)
  unfold E; omega

def stage (I : Finset α) (k : ℕ) (l : List α) : Finset α :=
  I ∪ (l.take (k-I.card)).toFinset

theorem stage_bounds {I J : Finset α} {l : List α} {k : ℕ}
    (h : l ∈ Ext (J \ I)) (sub : I ⊆ J) (di : Down I) (dj : Down J)
    (lo : I.card ≤ k) (hi : k ≤ J.card) :
    I ⊆ stage I k l ∧ stage I k l ⊆ J ∧ (stage I k l).card=k ∧ Down (stage I k l) := by
  let a := l.take (k-I.card)
  let b := l.drop (k-I.card)
  have full : a++b=l := List.take_append_drop ..
  have ol := (mem_ext.mp h).1
  rw [← full,OrderList,List.pairwise_append] at ol
  have aJ : ∀ x ∈ a, x ∈ J \ I := by
    intro x hx
    apply (ext_elements h x).mp
    rw [←full];exact List.mem_append_left _ hx
  change I ⊆ I ∪ a.toFinset ∧ I ∪ a.toFinset ⊆ J ∧
    (I ∪ a.toFinset).card=k ∧ Down (I ∪ a.toFinset)
  have sj : I ∪ a.toFinset ⊆ J := by
    refine union_subset sub ?_
    intro x hx
    exact (mem_sdiff.mp (aJ x (List.mem_toFinset.mp hx))).1
  refine ⟨subset_union_left,sj,?_,?_⟩
  · have sep : Disjoint I a.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx hxa
      exact (mem_sdiff.mp (aJ x (List.mem_toFinset.mp hxa))).2 hx
    have ol1 : OrderList a := ol.1
    rw [card_union_of_disjoint sep, List.toFinset_card_of_nodup ol1.nodup]
    dsimp [a]
    rw [List.length_take,ext_size h,card_sdiff_of_subset sub]
    omega
  · intro x y xy hy
    by_cases hxi : x ∈ I
    · exact mem_union_left _ hxi
    have xl := (ext_elements h x).mpr (mem_sdiff.mpr ⟨dj xy (sj hy),hxi⟩)
    have ya : y ∈ a := List.mem_toFinset.mp
      ((mem_union.mp hy).resolve_left fun yy => hxi (di xy yy))
    rw [←full,List.mem_append] at xl
    exact mem_union_right _ (List.mem_toFinset.mpr
      (xl.resolve_right fun xb => ol.2.2 y ya x xb xy))

end
end Balance
