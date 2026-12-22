module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.PosetLower

@[expose] public section

/-! The converse implication includes all pairs chosen by an adversary,
including pairs from the same chain. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

theorem one_order {x y : α} (xy : x ≤ y) {l : List α} (hl : l ∈ Ext univ) :
    l.idxOf x ≤ l.idxOf y := by
  have h : l.idxOf y < Fintype.card α := by
    have s := List.idxOf_lt_length_of_mem ((ext_elements hl y).mpr (mem_univ y))
    rwa [ext_size hl,card_univ] at s
  have d := (mem_levels.mp (level_stage (k:=l.idxOf y+1) h hl)).2
  have m := d xy ((mem_stage_iff hl y _).mpr (Nat.lt_succ_self _))
  exact Nat.le_of_lt_succ ((mem_stage_iff hl x _).mp m)

theorem occurs {x y : α} {d : ℝ} (hd : 0 ≤ d) (h : d < chance x y) :
    ∃ l ∈ Ext univ, l.idxOf x < l.idxOf y := by
  have p : 0 < wins x y := by
    have m := lt_of_le_of_lt hd h
    rw [chance,lt_div_iff₀ (realE_pos _),zero_mul] at m
    exact_mod_cast m
  unfold wins at p
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < (ahead x y).card by omega)
  exact ⟨l,mem_filter.mp hl⟩

theorem Two.cross_cut {A : Finset α} (ch : Two A) {d : ℝ} (hd : 0 ≤ d)
    {x y : α} (hx : x ∈ A) (hy : y ∈ Aᶜ)
    (xy : d < chance x y) (yx : d < chance y x) :
    HasOver d (encode A) := by
  obtain ⟨l,hl,ll⟩ := occurs hd xy
  obtain ⟨m,hm,mm⟩ := occurs hd yx
  let k := chainIndex A x + chainIndex Aᶜ y - 1
  have e : chainIndex A x + chainIndex Aᶜ y = k+1 := by
    unfold k;have := index_bounds hx;omega
  have hk : k ≤ Fintype.card α := by
    have := index_bounds hx
    have := index_bounds hy
    have sum := rnk_add A univ
    simp only [rnk,univ_inter,card_univ] at sum
    omega
  have h₁ := (ch.events hx hy e hl).2.mp ll
  have h₂ := (ch.events hx hy e hm).1.mp mm
  have b₁ := in_range A (level_stage hk hl)
  have b₂ := in_range A (level_stage hk hm)
  let i := chainIndex A x - loR A k
  have r : chainIndex A x=loR A k+i := by unfold i;omega
  have hi : i < spanR A k := by unfold spanR;omega
  obtain ⟨a,b⟩ := ch.frequencies hx hy hk e r hi.le
  let n := Fintype.card α - k
  have kn : k+n = Fintype.card α := by unfold n;omega
  have w : encode A = wordR A 0 k ++ wordR A k n := by
    unfold encode;rw [←kn,wordR_append,Nat.zero_add]
  obtain ⟨-,f,g⟩ := ch.rows_split w
  rw [wordR_len] at f g
  refine ⟨_,_,i,w,?_⟩
  rw [Over,f,g,FR_len,ch.total hk]
  rw [chance,lt_div_iff₀ (realE_pos _),a] at yx
  rw [chance,lt_div_iff₀ (realE_pos _),b,ch.total hk] at xy
  exact ⟨by omega,hi,yx,xy⟩

theorem Two.all_pairs {A : Finset α} (ch : Two A) {d : ℝ} (hd : 0 ≤ d) :
    HasPair α d ↔ HasOver d (encode A) := by
  refine ⟨?_,ch.from_cut⟩
  rintro ⟨x,y,-,xy,yx⟩
  have no : ¬ (x ≤ y ∨ y ≤ x) := by
    rintro (a|b)
    · obtain ⟨l,h,t⟩ := occurs hd yx
      exact (Nat.not_lt_of_ge (one_order a h)) t
    obtain ⟨l,h,t⟩ := occurs hd xy
    exact (Nat.not_lt_of_ge (one_order b h)) t
  by_cases ax : x ∈ A
  · have by' : y ∈ Aᶜ := mem_compl.mpr (fun ay => no (ch.first ax ay))
    exact ch.cross_cut hd ax by' xy yx
  have bx := mem_compl.mpr ax
  have ay : y ∈ A := by by_contra n; exact no (ch.second bx (mem_compl.mpr n))
  exact ch.cross_cut hd ay bx yx xy

end
end Balance
