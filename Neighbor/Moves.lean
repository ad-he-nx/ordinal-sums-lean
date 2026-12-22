module

public import Neighbor.Interior

@[expose] public section

/-! Four orders witnessing the necessity of a terminal comparison. -/
namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}

variable {r : α → ℕ} {a b : α}

theorem reference (h : StrictMono r) :
    ∃ l ∈ Ext univ, ∀ i j, r i < r j → l ∉ ahead j i := by
  obtain ⟨l,hl⟩ := ext_nonempty (univ : Finset α)
  obtain ⟨m,hm,ord⟩ := arrange hl (fun i => (r i : ℤ))
    (fun _ _ lt => by exact_mod_cast (h lt).le)
  exact ⟨m,hm,fun i j ij e => (mem_filter.mp e).2.asymm (ord i j (by exact_mod_cast ij))⟩

/-- Move b to either side of a. -/
theorem move_left (h : StrictMono r) (hr : Function.Injective r) (t : Terminal r a b)
    (flag : Prop) :
    ∃ l ∈ Ext univ, ∀ i j, r i < r j →
      (l ∈ ahead j i ↔ j = b ∧ (r a < r i ∨ (i = a ∧ flag))) := by
  let k := fun i : α => if i = b then (if flag then 2*(r a:ℤ)-1 else 2*(r a:ℤ)+1)
    else 2*(r i:ℤ)
  have ab := t.1
  have good : ∀ i j, i < j → k i ≤ k j := by
    intro i j ij
    have d := h ij
    have low : j = b → r i < r a := by
      rintro rfl
      rcases lt_trichotomy (r i) (r a) with e|e|e
      · exact e
      · exact (t.2.1 (hr e ▸ ij.le)).elim
      exact ((t.2.2 i e d).2 ij.le).elim
    unfold k
    split_ifs <;> grind
  obtain ⟨l,hl⟩ := ext_nonempty (univ : Finset α)
  obtain ⟨m,hm,ord⟩ := arrange hl k good
  refine ⟨m,hm,?_⟩
  intro i j ij
  have aeq : r a = r i → i = a := fun e => (hr e).symm
  have ai : i = a → r a = r i := fun e => congrArg r e.symm
  have ii : i = b → r i = r b := fun e => congrArg r e
  have jj : j = b → r j = r b := fun e => congrArg r e
  simp only [ahead,mem_filter,hm,true_and]
  by_cases e : j = b ∧ (r a < r i ∨ (i = a ∧ flag))
  · exact iff_of_true (ord j i (by unfold k;split_ifs <;> grind)) e
  exact iff_of_false (ord i j (by unfold k;split_ifs <;> grind)).asymm e

/-- Move a to either side of b. -/
theorem move_right (h : StrictMono r) (hr : Function.Injective r) (t : Terminal r a b)
    (flag : Prop) :
    ∃ l ∈ Ext univ, ∀ i j, r i < r j →
      (l ∈ ahead j i ↔ i = a ∧ (r j < r b ∨ (j = b ∧ flag))) := by
  let k := fun i : α => if i = a then (if flag then 2*(r b:ℤ)+1 else 2*(r b:ℤ)-1)
    else 2*(r i:ℤ)
  have ab := t.1
  have good : ∀ i j, i < j → k i ≤ k j := by
    intro i j ij
    have d := h ij
    have high : i = a → r b < r j := by
      rintro rfl
      rcases lt_trichotomy (r j) (r b) with e|e|e
      · exact ((t.2.2 j d e).1 ij.le).elim
      · exact (t.2.1 (hr e ▸ ij.le)).elim
      exact e
    unfold k
    split_ifs <;> grind
  obtain ⟨l,hl⟩ := ext_nonempty (univ : Finset α)
  obtain ⟨m,hm,ord⟩ := arrange hl k good
  refine ⟨m,hm,?_⟩
  intro i j ij
  have beq : r j = r b → j = b := fun e => hr e
  have bj : j = b → r j = r b := fun e => congrArg r e
  have ii : i = a → r i = r a := fun e => congrArg r e
  have jj : j = a → r j = r a := fun e => congrArg r e
  simp only [ahead,mem_filter,hm,true_and]
  by_cases e : i = a ∧ (r j < r b ∨ (j = b ∧ flag))
  · exact iff_of_true (ord j i (by unfold k;split_ifs <;> grind)) e
  exact iff_of_false (ord i j (by unfold k;split_ifs <;> grind)).asymm e

end
end Neighbor

