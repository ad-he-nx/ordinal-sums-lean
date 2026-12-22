module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Transition

@[expose] public section

/-! Probabilities of cuts can be computed without enumerating permutations. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

def through (A : Finset α) (k i : ℕ) : Finset (List α) :=
  (Ext univ).filter fun l => rnk A (stage ∅ k l) < loR A k+i

theorem level_stage {k : ℕ} (hk : k ≤ Fintype.card α) {l : List α} (hl : l ∈ Ext univ) :
    stage ∅ k l ∈ levels k := by
  have h : l ∈ Ext (univ \ (∅ : Finset α)) := by simpa using hl
  exact mem_levels.mpr (stage_bounds h (empty_subset _) empty_down all_down
    (by simp) (by simpa using hk)).2.2

theorem through_zero (A : Finset α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    through A k 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro l h
  obtain ⟨hl,t⟩ := mem_filter.mp h
  exact (not_lt_of_ge (in_range A (level_stage hk hl)).1) t

theorem through_full (A : Finset α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    through A k (spanR A k) = Ext univ := by
  ext l
  rw [through,mem_filter,and_iff_left_iff_imp]
  intro hl
  have := in_range A (level_stage hk hl)
  unfold spanR; omega

theorem Two.through_step {A : Finset α} (ch : Two A) {k i : ℕ} (hk : k ≤ Fintype.card α)
    (h : i < spanR A k) :
    (↑(through A k (i+1)).card : ℤ) =
      ↑(through A k i).card + at0 (FR A k) i * at0 (GR A k) i := by
  let T := cell A k (loR A k+i)
  have t : T ∈ levels k := (ch.cell_at hk h).1
  have rt : rnk A T=loR A k+i := (ch.cell_at hk h).2
  obtain ⟨ct,dt⟩ := mem_levels.mp t
  have spec : ∀ l, l ∈ via ∅ T univ ↔
      l ∈ Ext univ ∧ rnk A (stage ∅ k l)=loR A k+i := by
    intro l
    rw [via,mem_filter,sdiff_empty,ct]
    constructor
    · rintro ⟨hl,e⟩
      rw [e];exact ⟨hl,rt⟩
    · rintro ⟨hl,r⟩
      exact ⟨hl,ch.ident (level_stage hk hl) t (r.trans rt.symm)⟩
  have sep : Disjoint (through A k i) (via ∅ T univ) := by
    rw [Finset.disjoint_left]
    intro l a b
    exact (ne_of_lt (mem_filter.mp a).2) ((spec l).mp b).2
  have e : through A k (i+1) = through A k i ∪ via ∅ T univ := by
    ext l
    rw [through,mem_filter,mem_union,through,mem_filter,spec,←and_or_left]
    apply and_congr_right
    intro _
    omega
  rw [e,card_union_of_disjoint sep,Nat.cast_add,E_split (empty_subset T) (subset_univ T) dt,
      sdiff_empty,FR,GR,rowR_at _ _ _ h,rowR_at _ _ _ h]

theorem below_succ (f g : Row) (i : ℕ) :
    below f g (i+1) = below f g i + at0 f i * at0 g i := by
  induction i generalizing f g with
  | zero => cases f <;> cases g <;> simp [below,dot]
  | succ i ih =>
    cases f with
    | nil => simp [below,dot]
    | cons x f =>
      cases g with
      | nil => simp [below]
      | cons y g =>
        unfold below at *
        simp only [List.take_succ_cons,dot,at0_cons_succ]
        rw [ih,add_assoc]

theorem Two.through_count {A : Finset α} (ch : Two A) {k i : ℕ} (hk : k ≤ Fintype.card α)
    (h : i ≤ spanR A k) :
    (↑(through A k i).card : ℤ) = below (FR A k) (GR A k) i := by
  induction i with
  | zero => simp [through_zero A hk,below,dot]
  | succ i ih => rw [ch.through_step hk h,ih (by omega),below_succ]

theorem Two.total {A : Finset α} (ch : Two A) {k : ℕ} (hk : k ≤ Fintype.card α) :
    dot (FR A k) (GR A k) = E (univ : Finset α) := by
  have e := ch.through_count hk (le_refl (spanR A k))
  rw [through_full A hk,below,List.take_of_length_le (by simp)] at e
  exact e.symm

end
end Balance
