module

public import PreprintProofs.Aigner.TailRatio

@[expose] public section

/-! A rank cap pays for the sum of any initial segment of the tail
probabilities. The budget argument is independent of the poset size. -/
namespace Aigner.Tails
open scoped Classical
open Finset
variable {P : Type} [Fintype P] [PartialOrder P] {x : P}

lemma partial_sum (x : P) (s : ℕ) :
    ∑ i ∈ range (s+1), tail x i ≤
      (Runs.mass x:ℚ) - base x*((extensions P).card:ℚ) := by
  simp only [tail,← sum_boole]
  rw [sum_comm]
  unfold Runs.mass
  rw [Nat.cast_sum,mul_comm (base x:ℚ),← nsmul_eq_mul,← sum_const]
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro f hf
  have b := lower_rank (mem_extensions.mp hf) x
  have sub : (range (s+1)).filter (fun j => base x+j ≤ (f x).val) ⊆
      range ((f x).val+1-base x) := by
    intro i hi
    have := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  rw [sum_boole]
  have h := Finset.card_le_card sub
  rw [card_range] at h
  unfold Runs.rank
  rw [← Nat.cast_sub (by omega)]
  exact_mod_cast h

lemma tail_le (x : P) (s : ℕ) : tail x s ≤ (extensions P).card := by
  unfold tail
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

lemma cap {s : ℕ} {h z p : ℚ} (rat : Rates (tail x)) (hz : 0 < z)
    (bound : Runs.meanRank x ≤ base x+h)
    (geom : h ≤ ∑ j ∈ range (s+1), z^j) (round : z^s ≤ p) :
    tail x s / (extensions P).card ≤ p := by
  have hp : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  have b := (div_le_iff₀ hp).mp bound
  have a := partial_sum x s
  have lim : ∑ i ∈ range (s+1), tail x i ≤ tail x 0 * ∑ j ∈ range (s+1), z^j := by
    rw [tail_zero]
    linarith only [a,b,mul_le_mul_of_nonneg_right geom hp.le]
  have k := geometric_limit (tail_nn x) rat hz lim
  rw [tail_zero] at k
  apply (div_le_iff₀ hp).mpr
  exact k.trans ((mul_le_mul_of_nonneg_left round hp.le).trans_eq (mul_comm _ _))

end Aigner.Tails
