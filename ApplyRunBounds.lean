module

public import ApplyRunLaw

@[expose] public section

/-! The two rank bounds in (3) and the upper bound on the common
run length in (2). All probability spaces are finite. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

lemma t_mul (x y z : P) :
    t x y z * (extensions (Rem x y z)).card = totalU x y z := by
  have hp : (0:ℚ) < (extensions (Rem x y z)).card := by
    exact_mod_cast extensions_pos (Rem x y z)
  exact div_mul_cancel₀ _ hp.ne'

lemma t_pos (x y z : P) : 0 ≤ t x y z := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem usage (o : Opening x y z) (e : EqualStarts x y z) :
    used (rest x y z) z + used (rest x y z) y ≤ (extensions (Rem x y z)).card := by
  let E := extensions (Rem x y z)
  let A := E.filter (fun g => U g ≠ 0)
  let B := E.filter (fun g => V g ≠ 0)
  have dis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro g a b
    exact (exclusive o e g).elim (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2
  change A.card+B.card ≤ E.card
  rw [← Finset.card_union_of_disjoint dis]
  exact Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))

theorem t_le_one (o : Opening x y z) (e : EqualStarts x y z) : t x y z ≤ 1 := by
  have tp := t_pos x y z
  have tm := t_mul x y z
  have l := (from_deletion (rest x y z) z tm).1
  have tm' : t x y z * (extensions (Rem x y z)).card = totalV x y z := by
    rw [tm,equal_runs o e]
  have r := (from_deletion (rest x y z) y tm').1
  have hp : (0:ℚ) < (extensions (Rem x y z)).card := by
    exact_mod_cast extensions_pos (Rem x y z)
  have sum : (used (rest x y z) z:ℚ) + used (rest x y z) y ≤ (extensions (Rem x y z)).card := by
    exact_mod_cast usage o e
  apply le_of_mul_le_mul_right _ hp
  have bound := mul_le_mul_of_nonneg_left sum (add_nonneg zero_le_one tp)
  change t x y z * (extensions (Rem x y z)).card = total (rest x y z) z at tm
  change t x y z * (extensions (Rem x y z)).card = total (rest x y z) y at tm'
  linarith only [tm,tm',bound,l,r]

theorem rank_bounds (o : Opening x y z) (e : EqualStarts x y z) :
    meanRank x = 4/3 ∧ meanRank y ≤ 2+t x y z/3 ∧ meanRank z ≤ 8/3+2*t x y z/3 := by
  have tp := t_pos x y z
  have tm := t_mul x y z
  have tm' : t x y z * (extensions (Rem x y z)).card = totalV x y z := by
    rw [tm,equal_runs o e]
  have l := (from_deletion (rest x y z) z tm).2
  have r := (from_deletion (rest x y z) y tm').2
  change t x y z * (extensions (Rem x y z)).card = total (rest x y z) z at tm
  change t x y z * (extensions (Rem x y z)).card = total (rest x y z) y at tm'
  rw [← tm] at l
  rw [← tm'] at r
  have hp : (0:ℚ) < (extensions (Rem x y z)).card := by
    exact_mod_cast extensions_pos (Rem x y z)
  obtain ⟨eq,a,b⟩ := means o e
  rw [eq,a,b]
  refine ⟨rfl,add_le_add_right ?_ _,add_le_add_right ?_ _⟩
  · rw [div_le_iff₀ (by positivity),div_le_iff₀ hp]
    linarith only [r]
  · rw [div_le_iff₀ (by positivity),div_le_iff₀ hp]
    linarith only [l]

end Aigner.Runs
