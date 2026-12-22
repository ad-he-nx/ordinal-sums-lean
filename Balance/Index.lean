module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Cumulative

@[expose] public section

/-! Each cut between consecutive ideals in a level is a comparison of
two actual elements. Conversely each cross-chain pair has a unique
associated level (even if its comparison is deterministic). -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

def chainIndex (A : Finset α) (x : α) : ℕ := (A.filter (fun y => y ≤ x)).card

omit [DecidableEq α] [Fintype α] in
theorem index_bounds {A : Finset α} {x : α} (hx : x ∈ A) :
    1 ≤ chainIndex A x ∧ chainIndex A x ≤ A.card := by
  refine ⟨card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩,card_le_card (filter_subset _ _)⟩

omit [Fintype α] in
theorem InChain.rank_iff {A S : Finset α} {x : α} (ch : InChain A)
    (ds : Down S) (hx : x ∈ A) : x ∈ S ↔ chainIndex A x ≤ rnk A S := by
  constructor
  · intro xs
    apply card_le_card
    intro y hy
    obtain ⟨ya,yx⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨ds yx xs,ya⟩
  intro h
  by_contra n
  apply (Nat.not_lt_of_ge h)
  apply card_lt_card
  constructor
  · intro y hy
    obtain ⟨ys,ya⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨ya,(ch ya hx).resolve_right (fun le => n (ds le ys))⟩
  intro sub
  exact n (mem_inter.mp (sub (mem_filter.mpr ⟨hx,le_rfl⟩))).1

theorem Two.pair_at {A : Finset α} (ch : Two A) {k i : ℕ} (hk : k ≤ Fintype.card α)
    (lo : 0 < i) (hi : i < spanR A k) :
    ∃ x ∈ A, ∃ y ∈ Aᶜ, chainIndex A x = loR A k+i ∧
       chainIndex A x + chainIndex Aᶜ y = k+1 := by
  obtain ⟨s,rs⟩ := ch.cell_at hk (show i-1 < spanR A k by omega)
  obtain ⟨t,rt⟩ := ch.cell_at hk hi
  generalize cell A k (loR A k+(i-1))=S at s rs
  generalize cell A k (loR A k+i)=T at t rt
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  obtain ⟨ct,dt⟩ := mem_levels.mp t
  have r : rnk A S < rnk A T := by omega
  have ne : S ≠ T := by rintro rfl;omega
  obtain ⟨x,hx⟩ := diffs (ct.trans cs.symm) ne.symm
  obtain ⟨y,hy⟩ := diffs (cs.trans ct.symm) ne
  obtain ⟨xt,xs⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yt⟩ := mem_sdiff.mp hy
  have xa := ch.only_first s t r.le xt xs
  have yb := mem_compl.mpr (ch.only_second s t r.le ys yt)
  have hx1 := (ch.first.rank_iff dt xa).mp xt
  have hx2 := mt (ch.first.rank_iff ds xa).mpr xs
  have hy1 := (ch.second.rank_iff ds yb).mp ys
  have hy2 := mt (ch.second.rank_iff dt yb).mpr yt
  have := rnk_add A S
  have := rnk_add A T
  exact ⟨x,xa,y,yb,by omega,by omega⟩

theorem mem_stage_iff {l : List α} (hl : l ∈ Ext univ) (x : α) (k : ℕ) :
    x ∈ stage ∅ k l ↔ l.idxOf x < k := by
  have mem := (ext_elements hl x).mpr (mem_univ x)
  simp only [stage,card_empty,Nat.sub_zero,empty_union,List.mem_toFinset,
    List.mem_take_iff_idxOf_lt mem]

theorem Two.events {A : Finset α} {x y : α} (ch : Two A)
    (hx : x ∈ A) (hy : y ∈ Aᶜ) {k : ℕ}
    (e : chainIndex A x + chainIndex Aᶜ y = k+1)
    {l : List α} (hl : l ∈ Ext univ) :
    (l.idxOf y < l.idxOf x ↔ rnk A (stage ∅ k l) < chainIndex A x) ∧
    (l.idxOf x < l.idxOf y ↔ chainIndex A x ≤ rnk A (stage ∅ k l)) := by
  have hk : k ≤ Fintype.card α := by
    have := index_bounds hx
    have := index_bounds hy
    have sum := rnk_add A univ
    simp only [rnk,univ_inter,card_univ] at sum
    omega
  obtain ⟨cs,ds⟩ := mem_levels.mp (level_stage hk hl)
  have xs := (mem_stage_iff hl x k).symm.trans (ch.first.rank_iff ds hx)
  have ys := (mem_stage_iff hl y k).symm.trans (ch.second.rank_iff ds hy)
  have := rnk_add A (stage ∅ k l)
  omega

def ahead (x y : α) : Finset (List α) := (Ext univ).filter fun l => l.idxOf x < l.idxOf y
def wins (x y : α) : ℤ := (ahead x y).card

theorem Two.frequencies {A : Finset α} {x y : α} (ch : Two A)
    (hx : x ∈ A) (hy : y ∈ Aᶜ) {k i : ℕ} (hk : k ≤ Fintype.card α)
    (e : chainIndex A x + chainIndex Aᶜ y = k+1)
    (r : chainIndex A x=loR A k+i) (hi : i ≤ spanR A k) :
    wins y x = below (FR A k) (GR A k) i ∧
    wins x y = dot (FR A k) (GR A k) - below (FR A k) (GR A k) i := by
  have a : ahead y x = through A k i := by
    ext l
    rw [ahead,through,mem_filter,mem_filter]
    apply and_congr_right
    intro hl
    rw [(ch.events hx hy e hl).1,r]
  have b : ahead x y = Ext univ \ through A k i := by
    ext l
    rw [ahead,through,mem_filter,mem_sdiff,mem_filter]
    apply and_congr_right
    intro hl
    rw [(ch.events hx hy e hl).2,r]
    simp [hl]
  have sub : through A k i ⊆ Ext univ := filter_subset _ _
  rw [wins,wins,a,b,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
    ch.through_count hk hi,ch.total hk]
  exact ⟨rfl,rfl⟩

end
end Balance
