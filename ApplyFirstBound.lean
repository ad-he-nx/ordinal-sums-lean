module

public import ApplyFirstPair

@[expose] public section

/-! The two-point version of the insertion bound in §3. We compare
the two possible orders of the first choices. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical
noncomputable section
variable {r : Rel} {hit : ℕ → Bool} {S : Points} {x y : ℕ}

theorem win_upper (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S) (d : x ≠ y)
    (f : Free r S x) :
    win r S x y ≤ first r S x * height r (S.erase x) y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [win_rec s a b d,height_rec s (mem_erase.mpr ⟨d.symm,b⟩),
      mul_add,mul_one,mul_sum,erase_right_comm]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i hi
    obtain ⟨nx,ny,m⟩ := outside_spec hi
    have h := ih _ (erase_ssubset m) (mem_erase.mpr ⟨nx.symm,a⟩)
      (mem_erase.mpr ⟨ny.symm,b⟩) (f.erase i)
    apply le_trans (mul_le_mul_of_nonneg_left h (first_nn s S i))
    rw [← mul_assoc,← mul_assoc,erase_right_comm]
    exact mul_le_mul_of_nonneg_right (first_swap s f m) (reach_nn s _ _)

lemma win_height (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S) (d : x ≠ y)
    (f : Free r S x) : win r S x y ≤ first r S x * height r S y := by
  apply (win_upper s a b d f).trans
  exact mul_le_mul_of_nonneg_left
    (deletes s (selected.mpr ⟨a,f⟩) (by simp [atPoint,d] : atPoint y x = false))
    (first_nn s _ _)

lemma pair_le_time (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S)
    (d : x ≠ y) (l : hit x = false) (k : hit y = false) :
    first r S x + first r S y ≤ reach r hit S - 1 := by
  rw [hit_go s hit S,add_sub_cancel_left,← add_sum_erase _ _ a]
  apply add_le_add
  · simp only [go,l,Bool.false_eq_true,ite_false]
    exact le_mul_of_one_le_right (first_nn s _ _) (reach_ge_one s _ _)
  · apply le_trans _ (single_le_sum
      (f:=fun i => go r hit S i * reach r hit (S.erase i))
      (fun i _ => mul_nonneg (by unfold go; split; exact le_rfl; exact first_nn s _ _)
        (reach_nn s _ _)) (mem_erase.mpr ⟨d.symm,b⟩))
    simp only [go,k,Bool.false_eq_true,ite_false]
    exact le_mul_of_one_le_right (first_nn s _ _) (reach_ge_one s _ _)

end
end Aigner.Deletion

namespace Aigner.Runs
open OrderWords Aigner.Words Aigner.Deletion
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {x y z : P}

noncomputable def lead (u : P) := first (rel P) (labels P) (label u)

lemma lead_nn (u : P) : 0 ≤ lead u := first_nn (strict_rel P) _ _

lemma height_point (u : P) : height (rel P) (labels P) (label u) = meanRank u := by
  have eq (w : Seq) : w.findIdx (atPoint (label u)) = w.idxOf (label u) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.findIdx_cons,List.idxOf_cons,ih]
      simp [atPoint]
  rw [height,reach,score,← sum_words,← word_count]
  simp only [startAt,eq,index,meanRank,mass,rank,Nat.cast_sum,Nat.cast_add,Nat.cast_one]

lemma prob_le_height {u v : Subtype R} (ne : u ≠ v) (mu : minimal u) :
    prob (Subtype R) u v ≤ lead u * meanRank v := by
  rw [← win_eq_prob,← height_point v]
  exact win_height (strict_rel _) (mem_labels u) (mem_labels v)
    (label_inj.ne ne) ((label_free u).mpr mu)

lemma pair_mass (o : Opening x y z) (e : EqualStarts x y z)
    {u v : Rem x y z} {c : P} (kind : c = z ∨ c = y)
    (ne : u ≠ v) (a : candidate (rest x y z) c u) (b : candidate (rest x y z) c v) :
    lead u + lead v ≤ t x y z := by
  have aux := pair_le_time (strict_rel (Rem x y z)) (mem_labels u) (mem_labels v)
    (label_inj.ne ne) (target_false.mpr a.2) (target_false.mpr b.2)
  have he : t x y z*(extensions (Rem x y z)).card = total (rest x y z) c := by
    rw [t_mul]
    rcases kind with rfl|rfl
    · rfl
    · exact congrArg Nat.cast (equal_runs o e)
  rw [run_mean _ _ he] at aux
  unfold lead
  linarith only [aux]

end Aigner.Runs
