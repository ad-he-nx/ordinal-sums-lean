module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.BandSize

@[expose] public section

/-! The recovered set of possible ranks is exactly the prescribed band. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

namespace Band
open Person
variable (B : Band)

@[simp] theorem team_size : B.team.card = B.a :=
  B.left_size _ le_rfl (by simp) (by simp)

@[simp] theorem other_size : B.teamᶜ.card = B.b :=
  B.right_size _ le_rfl (by simp) (by simp)

theorem recover {k : ℕ} {S : Finset (Person B)} (s : S ∈ levels k) :
    B.Valid k (rnk B.team S) := by
  obtain ⟨cs,d⟩ := mem_levels.mp s
  have hk : k ≤ B.a+B.b := by
    rw [←cs,←B.card_people];exact card_le_univ _
  have p : rnk B.team S ≤ B.a := by rw [←B.team_size];exact card_le_card inter_subset_right
  have q : rnk B.teamᶜ S ≤ B.b := by rw [←B.other_size];exact card_le_card inter_subset_right
  have sum := rnk_add B.team S
  obtain ⟨l₁,l₂,l₃⟩ := B.limits (B.lower hk)
  obtain ⟨u₁,u₂,u₃⟩ := B.limits (B.upper hk)
  refine ⟨hk,?_,?_⟩
  · by_contra! h
    let i : Fin B.a := ⟨rnk B.team S,by omega⟩
    let j : Fin B.b := ⟨k - B.lo k,by omega⟩
    have jIn : right j ∈ S := (B.mem_right d j).mpr (by simp only [j];omega)
    have rel : left i ≤ right j := by
      intro n r v hj
      simp only [present,i,j] at hj ⊢
      have vr := v.2
      rcases le_total k n with le|le
      · have := B.slope le v.1;omega
      have := B.slope le hk;omega
    have h' := (B.mem_left d i).mp (d rel jIn)
    exact Nat.lt_irrefl _ h'
  · by_contra! h
    let i : Fin B.a := ⟨B.hi k,by omega⟩
    let j : Fin B.b := ⟨rnk B.teamᶜ S,by omega⟩
    have iIn : left i ∈ S := (B.mem_left d i).mpr h
    have rel : right j ≤ left i := by
      intro n r v hi
      simp only [present,i,j] at hi ⊢
      have vr := v.2
      rcases le_total k n with le|le
      · have := B.slope le v.1;omega
      have := B.slope le hk;omega
    have h' := (B.mem_right d j).mp (d rel iIn)
    exact Nat.lt_irrefl _ h'

theorem endpoints {k : ℕ} (h : k ≤ B.a+B.b) :
    loR B.team k = B.lo k ∧ hiR B.team k = B.hi k := by
  have hk : k ≤ Fintype.card (Person B) := by rwa [card_people]
  obtain ⟨S,s,rs⟩ := lo_attain B.team hk
  obtain ⟨T,t,rt⟩ := hi_attain B.team hk
  have l := (in_range B.team (B.init_level (B.lower h))).1
  have u := (in_range B.team (B.init_level (B.upper h))).2
  rw [(B.init_ranks (B.lower h)).1] at l
  rw [(B.init_ranks (B.upper h)).1] at u
  exact ⟨le_antisymm l ((B.recover s).2.1.trans rs.le),
    le_antisymm (rt.ge.trans (B.recover t).2.2) u⟩

theorem indecomposable (width : ∀ k, 0 < k → k < B.a+B.b → B.lo k < B.hi k) :
    Indecomp (Person B) := by
  intro S d sne ns
  have h : S.card < B.a+B.b := by
    rw [←card_people,←card_univ]
    exact card_lt_card ⟨subset_univ _,fun s => ns (Subset.antisymm (subset_univ _) s)⟩
  have w := width S.card (card_pos.mpr sne) h
  have s : S ∈ levels S.card := mem_levels.mpr ⟨rfl,d⟩
  obtain ⟨T,t,ne⟩ : ∃ T ∈ levels S.card, S ≠ T := by
    by_cases z : rnk B.team S=B.lo S.card
    · refine ⟨_,B.init_level (B.upper h.le),?_⟩
      intro eq
      have e := (B.init_ranks (B.upper h.le)).1
      exact (ne_of_lt w) (z.symm.trans ((congrArg (rnk B.team) eq).trans e))
    refine ⟨_,B.init_level (B.lower h.le),?_⟩
    intro eq;exact z ((congrArg (rnk B.team) eq).trans (B.init_ranks (B.lower h.le)).1)
  obtain ⟨ct,dt⟩ := mem_levels.mp t
  obtain ⟨x,hx⟩ := diffs ct.symm ne
  obtain ⟨y,hy⟩ := diffs ct ne.symm
  exact ⟨x,(mem_sdiff.mp hx).1,y,(mem_sdiff.mp hy).2,fun xy =>
    (mem_sdiff.mp hx).2 (dt xy (mem_sdiff.mp hy).1)⟩

end Band
end
end Balance
