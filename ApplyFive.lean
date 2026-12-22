module

public import ApplyTotal

@[expose] public section

/-! Average the five ranks in §4 by summing the indicator tails. -/
namespace Aigner.Runs
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
variable {R : P → Prop}

omit [PartialOrder P] in
lemma sum_prior (W : Finset (Subtype R)) (n : W.card = 5) (f : Ranks P) :
    ∑ u ∈ W, (prior W u f).card = 10 := by
  let L (u v : Subtype R) : ℕ := if f v.val < f u.val then 1 else 0
  have b (u : Subtype R) (hu : u ∈ W) :
      ∑ v ∈ W, (L u v + L v u) = 4 := by
    rw [← add_sum_erase _ _ hu]
    have eq (v) (hv : v ∈ W.erase u) : L u v + L v u = 1 := by
      have d : f v.val ≠ f u.val := f.injective.ne
        (fun eq => (mem_erase.mp hv).1 (Subtype.ext eq))
      rcases lt_or_gt_of_ne d with lt|lt <;> simp [L,lt,lt.asymm]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,card_erase_of_mem hu,n]
    simp [L]
  have z : (∑ u ∈ W, ∑ v ∈ W, (L u v + L v u)) = 20 := by
    rw [sum_congr rfl b,sum_const,nsmul_eq_mul,n]; decide
  simp only [sum_add_distrib] at z
  rw [sum_comm (f:=fun u v => L v u)] at z
  have eq (u : Subtype R) : ∑ v ∈ W, L u v = (prior W u f).card := by
    simp [L,prior]
  simp only [eq] at z
  omega

omit [PartialOrder P] in
lemma early_sum (A : Subtype R → Prop) (W : Finset (Subtype R)) (f : Ranks P) :
    ∑ u ∈ W, skipAll A u f = earlyCount A W f := by
  simp only [skipAll,earlyCount,sum_boole,Nat.cast_id]

omit [PartialOrder P] in
lemma five_events (A : Subtype R → Prop) (W : Finset (Subtype R)) (n : W.card = 5)
    (f : Ranks P) : (earlyCount A W f:ℚ) = tailEvent A W 1 f + tailEvent A W 2 f +
      tailEvent A W 3 f + tailEvent A W 4 f + tailEvent A W 5 f := by
  have ub : earlyCount A W f ≤ 5 := (card_le_card (filter_subset _ W)).trans_eq n
  unfold tailEvent
  have h : ∀ i : ℕ, i ≤ 5 → (i:ℚ) = (if 1 ≤ i then 1 else 0) +
      (if 2 ≤ i then 1 else 0) + (if 3 ≤ i then 1 else 0) +
      (if 4 ≤ i then 1 else 0) + (if 5 ≤ i then 1 else 0) := by
    intro i hi
    have q : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  exact h _ ub

lemma five_ranks (o : Opening x y z) (e : EqualStarts x y z)
    (W : Finset (Rem x y z)) (n : W.card = 5)
    (later : ∀ u ∈ W, y < u.val ∧ z < u.val)
    {f : Ranks P} (hf : f ∈ extensions P) :
    40 ≤ (∑ u ∈ W, rank u.val f) + earlyCount (candidate (rest x y z) z) W f +
      earlyCount (candidate (rest x y z) y) W f := by
  have q := sum_le_sum (fun u m => one_rank o e W later hf (u:=u) m)
  simp only [sum_add_distrib,early_sum,sum_prior W n,sum_const,nsmul_eq_mul,n,
    Nat.cast_id] at q
  exact q

def loss (E : ℚ) (k : ℕ) := (2-E)*(1-E)^k
def net (E : ℚ) := 40 - (loss E 1 + loss E 2 + loss E 3 + loss E 4 + loss E 5)

set_option maxHeartbeats 1500000 in
theorem five_mean (o : Opening x y z) (e : EqualStarts x y z)
    (W : Finset (Rem x y z)) (n : W.card = 5)
    (later : ∀ u ∈ W, y < u.val ∧ z < u.val) :
    net (Rank.runRatio (t x y z)) ≤ ∑ u ∈ W, meanRank u.val := by
  let X := candidate (rest x y z) z
  let Y := candidate (rest x y z) y
  have base (f) (hf : f ∈ extensions P) : (40:ℚ) ≤
      (∑ u ∈ W, (rank u.val f:ℚ)) + earlyCount X W f + earlyCount Y W f := by
    exact_mod_cast five_ranks o e W n later hf
  have be := sum_le_sum base
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,five_events X W n,five_events Y W n] at be
  rw [sum_comm (s:=extensions P) (t:=W)] at be
  have eq (u : Rem x y z) :
      ∑ f ∈ extensions P, (rank u.val f:ℚ) = meanRank u.val * (extensions P).card := by
    rw [mean_eq,mass,Nat.cast_sum]
  simp only [eq,← sum_mul] at be
  have p : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  apply le_of_mul_le_mul_right _ p
  have bound := survival o e W later
  have a := bound 0
  have b := bound 1
  have c := bound 2
  have d := bound 3
  have g := bound 4
  simp only [Nat.reduceAdd] at a b c d g
  unfold net loss
  linarith! only [be,a,b,c,d,g]

end
end Aigner.Runs
