module

public import ApplyDeletion

@[expose] public section

/-! Strict stopping inequality for §3. While a run continues, removing a
minimum cannot lower the probability that the next point ends the run.
Finite induction gives a strict bound even at the balance endpoint. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical
noncomputable section
variable {r : Rel} {hit : ℕ → Bool} {S : Points} {x i : ℕ}

def stop (r : Rel) (hit : ℕ → Bool) (S : Points) :=
  ∑ j ∈ S, if hit j then first r S j else 0

def go (r : Rel) (hit : ℕ → Bool) (S : Points) (j : ℕ) :=
  if hit j then 0 else first r S j

lemma stop_nonneg (s : OrderWords.Strict r) (hit : ℕ → Bool) (S : Points) :
    0 ≤ stop r hit S := by
  apply sum_nonneg
  intro i _
  split
  · exact first_nn s _ _
  · exact le_rfl

lemma sum_go (s : OrderWords.Strict r) (hit : ℕ → Bool) (ne : S.Nonempty) :
    ∑ i ∈ S, go r hit S i = 1 - stop r hit S := by
  rw [eq_sub_iff_add_eq,stop,← sum_add_distrib,← dist s ne]
  refine sum_congr rfl fun i _ => ?_
  cases h : hit i <;> simp [go,h]

lemma stop_le (s : OrderWords.Strict r) (hit : ℕ → Bool) (S : Points) :
    stop r hit S ≤ 1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S; simp [stop]
  rw [← dist s h]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact first_nn s _ _

lemma first_increases (s : OrderWords.Strict r) (hi : i ∈ S) (f : Free r S i)
    (hx : x ∈ S) (ne : x ≠ i) : first r S x ≤ first r (S.erase i) x := by
  have t := first_down s x (mem_erase.mpr ⟨ne,hx⟩) (notMem_erase i S) (f.erase i)
  rwa [insert_erase hi] at t

lemma stop_increases (s : OrderWords.Strict r) (hi : i ∈ S) (f : Free r S i)
    (miss : hit i = false) : stop r hit S ≤ stop r hit (S.erase i) := by
  unfold stop
  rw [← add_sum_erase _ _ hi,miss,ite_eq_right (by decide : false ≠ true),zero_add]
  apply sum_le_sum
  intro j hj
  obtain ⟨ne,m⟩ := mem_erase.mp hj
  split
  · exact first_increases s hi f m ne
  · exact le_rfl

lemma hit_go (s : OrderWords.Strict r) (hit : ℕ → Bool) (S : Points) :
    reach r hit S = 1+∑ i ∈ S, go r hit S i * reach r hit (S.erase i) := by
  rw [(show reach r hit S = _ from hit_walk s hit S)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  cases h : hit i <;> simp [step,go,h]

lemma immediate (s : OrderWords.Strict r) (one : stop r hit S = 1) :
    reach r hit S = 1 := by
  have ne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at one
    simp [stop] at one
  have z := sum_go s hit ne
  rw [one,sub_self] at z
  have every := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ S) =>
    show 0 ≤ go r hit S i from by unfold go; split; exact le_rfl; exact first_nn s _ _)).mp z
  rw [hit_go s hit S,sum_eq_zero (fun i hi => by rw [every i hi,zero_mul]),add_zero]

theorem strict_stop (s : OrderWords.Strict r) (lt : stop r hit S < 1) :
    stop r hit S * reach r hit S < 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S; simp [stop]
    have z := sum_go s hit h
    have g : ∃ j ∈ S, 0 < go r hit S j := by
      by_contra! hno
      have n := sum_nonpos hno
      rw [z] at n
      exact (sub_pos.mpr lt).not_ge n
    obtain ⟨j,hj,pos⟩ := g
    have aux (i) (hi : i ∈ S) (p : 0 < go r hit S i) :
        stop r hit S * (go r hit S i * reach r hit (S.erase i)) < go r hit S i := by
      have f : Free r S i := by
        by_contra bad
        simp [go,first_zero bad] at p
      have miss : hit i = false := by
        cases e : hit i
        · rfl
        · simp [go,e] at p
      have k := stop_increases s hi f miss
      have l : stop r hit S * reach r hit (S.erase i) < 1 := by
        rcases lt_or_eq_of_le (stop_le s hit (S.erase i)) with u|u
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right k (reach_nn s _ _))
            (ih _ (erase_ssubset hi) u)
        · rw [immediate s u,mul_one]; exact lt
      rw [mul_left_comm]
      exact (mul_lt_mul_of_pos_left l p).trans_eq (mul_one _)
    have b : stop r hit S * (∑ i ∈ S, go r hit S i * reach r hit (S.erase i)) <
        ∑ i ∈ S, go r hit S i := by
      rw [mul_sum]
      apply sum_lt_sum _ ⟨j,hj,aux j hj pos⟩
      intro i hi
      have a : 0 ≤ go r hit S i := by unfold go; split; exact le_rfl; exact first_nn s _ _
      rcases lt_or_eq_of_le a with p|p
      · exact (aux i hi p).le
      · rw [← p,zero_mul,mul_zero]
    rw [hit_go s hit S]
    linarith only [b,z]

end
end Aigner.Deletion
