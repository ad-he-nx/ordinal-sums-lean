module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Band
public import Balance.Index

@[expose] public section

/-! Prefix sizes and the indices of the two kinds of elements. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

namespace Band
open Person
variable (B : Band)

theorem left_size (S : Finset (Person B)) {m : ℕ} (h : m ≤ B.a)
    (l : ∀ i : Fin B.a, left i ∈ S ↔ i.val < m)
    (r : ∀ j : Fin B.b, right j ∉ S) : S.card=m := by
  rw [←card_range m]
  symm
  refine card_bij (fun i hi => left ⟨i,lt_of_lt_of_le (mem_range.mp hi) h⟩) ?_ ?_ ?_
  · intro i hi;exact (l _).mpr (mem_range.mp hi)
  · intro i _ j _ e
    exact congrArg Fin.val (Person.left.inj e)
  · intro x hx
    cases x with
    | left i => exact ⟨i.val,mem_range.mpr ((l i).mp hx),rfl⟩
    | right j => exact False.elim (r j hx)

theorem right_size (S : Finset (Person B)) {m : ℕ} (h : m ≤ B.b)
    (l : ∀ i : Fin B.a, left i ∉ S)
    (r : ∀ j : Fin B.b, right j ∈ S ↔ j.val < m) : S.card=m := by
  rw [←card_range m]
  symm
  refine card_bij (fun j hj => right ⟨j,lt_of_lt_of_le (mem_range.mp hj) h⟩) ?_ ?_ ?_
  · intro j hj;exact (r _).mpr (mem_range.mp hj)
  · intro i _ j _ e
    exact congrArg Fin.val (Person.right.inj e)
  · intro x hx
    cases x with
    | left i => exact False.elim (l i hx)
    | right j => exact ⟨j.val,mem_range.mpr ((r j).mp hx),rfl⟩

@[simp] theorem left_index (i : Fin B.a) : chainIndex B.team (left i) = i.val+1 := by
  apply B.left_size _ i.isLt
  · intro j
    rw [mem_filter,and_iff_right (B.is_left j)]
    exact (B.ll j i).trans (show j ≤ i ↔ j.val < i.val+1 from by omega)
  simp

@[simp] theorem right_index (j : Fin B.b) : chainIndex B.teamᶜ (right j) = j.val+1 := by
  apply B.right_size _ j.isLt
  · simp
  intro i
  rw [mem_filter,and_iff_right (mem_compl.mpr (B.not_left i))]
  exact (B.rr i j).trans (show i ≤ j ↔ i.val < j.val+1 from by omega)

theorem mem_left {S : Finset (Person B)} (d : Down S) (i : Fin B.a) :
    left i ∈ S ↔ i.val < rnk B.team S := by
  rw [B.chains.first.rank_iff d (B.is_left i),left_index]
  omega

theorem mem_right {S : Finset (Person B)} (d : Down S) (j : Fin B.b) :
    right j ∈ S ↔ j.val < rnk B.teamᶜ S := by
  rw [B.chains.second.rank_iff d (mem_compl.mpr (B.not_left j)),right_index]
  omega

def initSet (k r : ℕ) := univ.filter (B.present k r)

theorem init_ranks {k r : ℕ} (v : B.Valid k r) :
    rnk B.team (B.initSet k r) = r ∧ rnk B.teamᶜ (B.initSet k r)=k-r := by
  obtain ⟨-,u,t⟩ := B.limits v
  unfold rnk
  exact ⟨B.left_size _ u (by simp [initSet,present]) (by simp),
    B.right_size _ t (by simp) (by simp [initSet,present])⟩

theorem init_level {k r : ℕ} (v : B.Valid k r) :
    B.initSet k r ∈ levels k := by
  apply mem_levels.mpr
  constructor
  · have := B.limits v
    rw [←rnk_add B.team,(B.init_ranks v).1,(B.init_ranks v).2]
    omega
  intro x y xy hy
  exact mem_filter.mpr ⟨mem_univ _,xy k r v (mem_filter.mp hy).2⟩

end Band
end
end Balance
