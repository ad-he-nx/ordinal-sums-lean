module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Ideals

@[expose] public section

/-! Move one step along a level by exchanging a maximal element for a
minimal one. The same operation detects internal ordinal-sum boundaries. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

theorem exchange_down {S : Finset α} {x y : α} (ds : Down S)
    (mx : Minimal (fun i => i ∈ Sᶜ) x) (my : Maximal (fun i => i ∈ S) y)
    (n : ¬y ≤ x) : Down (insert x (S.erase y)) := by
  intro i j le ij
  rw [mem_insert,mem_erase]
  rcases mem_insert.mp ij with rfl|h
  · by_cases hi : i ∈ S
    · exact Or.inr ⟨fun eq => n (eq ▸ le),hi⟩
    exact Or.inl (le_antisymm le (mx.2 (mem_compl.mpr hi) le))
  · obtain ⟨ne,js⟩ := mem_erase.mp h
    refine Or.inr ⟨?_,ds le js⟩
    rintro rfl
    exact ne (le_antisymm (my.2 js le) le)

omit [PartialOrder α] [Fintype α] in
theorem exchange_card {S : Finset α} {x y : α} (hx : x ∉ S) (hy : y ∈ S) :
    (insert x (S.erase y)).card = S.card := by
  rw [card_insert_of_notMem (fun h => hx (mem_of_mem_erase h)),card_erase_of_mem hy]
  have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
  omega

theorem other_of_witness {S : Finset α} {k : ℕ}
    (s : S ∈ levels k) (w : ∃ a ∈ S, ∃ b ∉ S, ¬ a ≤ b) :
    ∃ T ∈ levels k, T ≠ S := by
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  obtain ⟨a,ha,b,hb,n⟩ := w
  obtain ⟨y,ay,my⟩ := Finset.exists_le_maximal S ha
  obtain ⟨x,xb,mx⟩ := Finset.exists_le_maximal (α := OrderDual α) (Sᶜ) (mem_compl.mpr hb)
  have mx' : Minimal (fun i => i ∈ Sᶜ) x := mx
  have ox : x ∉ S := mem_compl.mp mx'.1
  have yx : ¬y ≤ x := fun z => n (ay.trans (z.trans xb))
  refine ⟨_,mem_levels.mpr ⟨(exchange_card ox my.1).trans cs,exchange_down ds mx' my yx⟩,?_⟩
  intro e
  exact ox (e ▸ mem_insert_self x (S.erase y))

theorem Indecomp.other (ind : Indecomp α) {S : Finset α} {k : ℕ}
    (s : S ∈ levels k) (h : 0 < k) (hk : k < Fintype.card α) :
    ∃ T ∈ levels k, T ≠ S := by
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  have sne : S ≠ univ := by intro t; rw [t,card_univ] at cs; omega
  exact other_of_witness s (ind S ds (card_pos.mp (by omega)) sne)

theorem Two.only_first {A S T : Finset α} {k : ℕ} (ch : Two A)
    (s : S ∈ levels k) (t : T ∈ levels k) (r : rnk A S ≤ rnk A T)
    {x : α} (xt : x ∈ T) (xs : x ∉ S) : x ∈ A := by
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  obtain ⟨ct,dt⟩ := mem_levels.mp t
  have hs := rnk_add A S
  have ht := rnk_add A T
  by_contra h
  exact xs (mem_inter.mp (ch.second.nested dt ds (by omega)
    (mem_inter.mpr ⟨xt,mem_compl.mpr h⟩))).1

theorem Two.only_second {A S T : Finset α} {k : ℕ} (ch : Two A)
    (s : S ∈ levels k) (t : T ∈ levels k) (r : rnk A S ≤ rnk A T)
    {y : α} (ys : y ∈ S) (yt : y ∉ T) : y ∉ A :=
  fun ya => yt (mem_inter.mp (ch.first.nested (mem_levels.mp s).2
    (mem_levels.mp t).2 r (mem_inter.mpr ⟨ys,ya⟩))).1

omit [PartialOrder α] [Fintype α] in
theorem diffs {S T : Finset α} (e : S.card=T.card) (n : S ≠ T) :
    (S \ T).Nonempty := by
  by_contra h
  apply n
  exact eq_of_subset_of_card_le (by
    intro i hi
    by_contra ni
    exact h ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩) e.ge

theorem Two.next {A S T : Finset α} {k : ℕ} (ch : Two A)
    (s : S ∈ levels k) (t : T ∈ levels k) (r : rnk A S < rnk A T) :
    ∃ V ∈ levels k, rnk A V = rnk A S + 1 := by
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  obtain ⟨ct,dt⟩ := mem_levels.mp t
  have n : S ≠ T := by rintro rfl; omega
  obtain ⟨x,mx⟩ := Finset.exists_minimal (diffs (ct.trans cs.symm) n.symm)
  obtain ⟨y,my⟩ := Finset.exists_maximal (diffs (cs.trans ct.symm) n)
  obtain ⟨xt,xs⟩ := mem_sdiff.mp mx.1
  obtain ⟨ys,yt⟩ := mem_sdiff.mp my.1
  have xm : Minimal (fun i => i ∈ Sᶜ) x := by
    refine ⟨mem_compl.mpr xs,?_⟩
    intro i hi le
    exact mx.2 (mem_sdiff.mpr ⟨dt le xt,mem_compl.mp hi⟩) le
  have ym : Maximal (fun i => i ∈ S) y := by
    refine ⟨ys,?_⟩
    intro i hi le
    exact my.2 (mem_sdiff.mpr ⟨hi,fun it => yt (dt le it)⟩) le
  have yx : ¬y ≤ x := fun le => yt (dt le xt)
  refine ⟨_,mem_levels.mpr ⟨(exchange_card xs ys).trans cs,exchange_down ds xm ym yx⟩,?_⟩
  have xa := ch.only_first s t r.le xt xs
  have ya := ch.only_second s t r.le ys yt
  have u : insert x (S.erase y) ∩ A = insert x (S ∩ A) := by
    ext z
    simp only [mem_inter,mem_insert,mem_erase]
    have zx : z=x → z ∈ A := by rintro rfl;exact xa
    have zy : z=y → z ∉ A := by rintro rfl;exact ya
    tauto
  rw [rnk,u,card_insert_of_notMem (fun h => xs (mem_inter.mp h).1)]
  rfl

end
end Balance
