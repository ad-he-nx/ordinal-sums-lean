module

public import ApplyContest
public import ApplyRunBounds

@[expose] public section

/-! Section 3, the comparison in R when one of the two kinds of
minimal points has only one representative. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical
noncomputable section
variable {r : Rel} {hit : ℕ → Bool} {S : Points} {x y : ℕ}

lemma one_miss (s : OrderWords.Strict r) (a : x ∈ S) (f : Free r S x)
    (only : ∀ i ∈ S, Free r S i → (hit i = false ↔ i = x)) :
    1-stop r hit S = first r S x := by
  rw [← sum_go s hit ⟨x,a⟩,sum_eq_single_of_mem x a]
  · simp [go,(only x a f).mpr rfl]
  · intro j hj ne
    by_cases g : Free r S j
    · have h : hit j = true := Bool.eq_true_of_not_eq_false (mt (only _ hj g).mp ne)
      simp [go,h]
    · simp [go,first_zero g]

lemma reach_ge_one (s : OrderWords.Strict r) (hit : ℕ → Bool) (S : Points) :
    1 ≤ reach r hit S := by
  rw [hit_go s hit S]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro i _
  apply mul_nonneg _ (reach_nn s _ _)
  unfold go
  split
  · exact le_rfl
  · exact first_nn s _ _

lemma first_le_time (s : OrderWords.Strict r) (a : x ∈ S) (miss : hit x = false) :
    first r S x ≤ reach r hit S - 1 := by
  rw [hit_go s hit S,add_sub_cancel_left]
  calc
    _ ≤ go r hit S x * reach r hit (S.erase x) := by
      simp only [go,miss,Bool.false_eq_true,ite_false]
      exact le_mul_of_one_le_right (first_nn s _ _) (reach_ge_one s _ _)
    _ ≤ _ := single_le_sum (f:=fun i => go r hit S i * reach r hit (S.erase i))
      (fun i _ => mul_nonneg (by unfold go; split; exact le_rfl; exact first_nn s _ _)
        (reach_nn s _ _)) a

lemma singleton_wins {t : ℚ} (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S)
    (d : x ≠ y) (f : Free r S x) (g : Free r S y)
    (only : ∀ i ∈ S, Free r S i → (hit i = false ↔ i = x))
    (duration : reach r hit S = 1+t) (short : first r S y ≤ t) :
    1/3 < win r S x y := by
  have pos := (first_positive s g).trans_le short
  have miss := one_miss s a f only
  have bound : stop r hit S < 1 := by linarith only [miss,first_positive s f]
  have strict := strict_stop s bound
  rw [duration] at strict
  have lower : t/(1+t) < first r S x := by
    apply (div_lt_iff₀ (by linarith : 0 < 1+t)).mpr
    rw [← miss]
    linarith only [strict]
  have ins : (1+1/t)/2 ≤ height r S y := by
    have le := div_le_div_of_nonneg_left zero_le_one (first_positive s g) short
    linarith only [le,insertion s b g]
  exact Rank.singleton pos lower ins (win_lower s a b d) (win_delay s a b d)

end
end Aigner.Deletion

namespace Aigner.Runs
open OrderWords Aigner.Words Aigner.Deletion
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop}

omit [Fintype P] in
def minimal (u : Subtype R) := ∀ v, ¬ v < u

lemma label_free (u : Subtype R) :
    Free (rel (Subtype R)) (labels (Subtype R)) (label u) ↔ minimal u := by
  constructor
  · exact fun f v h => f _ (mem_labels v) ⟨v,u,rfl,rfl,h⟩
  rintro h i _ ⟨v,w,_,e,lt⟩
  obtain rfl := label_inj e
  exact h v lt

lemma win_eq_prob (u v : P) :
    win (rel P) (labels P) (label u) (label v) = prob P u v := by
  rw [win,score,← sum_words,← word_count]
  simp only [towards,index,prob,Finset.sum_boole,Fin.lt_def]

lemma run_mean (R : P → Prop) (c : P) {t : ℚ}
    (ht : t*((extensions (Subtype R)).card:ℚ) = total R c) :
    reach (rel (Subtype R)) (target R c) (labels (Subtype R)) = 1+t := by
  have sp := strict_rel (Subtype R)
  apply mul_right_cancel₀ (mass_pos sp (labels (Subtype R))).ne'
  rw [Deletion.reach_sum sp,← dur_total,← word_count]
  linarith only [ht]

/-- Every possible first point not above c is u, and v can head
the opposite run. Both runs have the same mean. -/
theorem singleton_probability {u v : Subtype R} {c d : P}
    (ne : u ≠ v) (mu : minimal u) (mv : minimal v)
    (only : ∀ i : Subtype R, minimal i → (¬ c < i.val ↔ i = u))
    (other : ¬ d < v.val) (eq : total R c = total R d) :
    1/3 < prob (Subtype R) u v := by
  let t := (total R c:ℚ) / (extensions (Subtype R)).card
  have pos : (0:ℚ) < (extensions (Subtype R)).card := by exact_mod_cast extensions_pos _
  have tp : t*(extensions (Subtype R)).card = total R c := div_mul_cancel₀ _ pos.ne'
  rw [← win_eq_prob]
  have s := strict_rel (Subtype R)
  refine singleton_wins s (mem_labels u) (mem_labels v) (label_inj.ne ne)
    ((label_free u).mpr mu) ((label_free v).mpr mv) ?_ (run_mean R c tp) ?_
  · intro i hi f
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hi
    rw [target_false,only w ((label_free w).mp f),label_inj.eq_iff]
  · have le := first_le_time s (mem_labels v) (target_false.mpr other)
    rw [run_mean R d (tp.trans (congrArg Nat.cast eq))] at le
    linarith only [le]

end Aigner.Runs
