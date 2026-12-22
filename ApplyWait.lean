module

public import ApplyMean

@[expose] public section

/-! Section 4. Count watched points before the first hit. A uniform
hazard bound controls every tail. A second bound applies to each of
the extra insertion slots coming from a run of the opposite kind. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical
noncomputable section
variable {r : Rel} {hit watch block : ℕ → Bool} {S : Points} {E : ℚ}

def misses (hit watch : ℕ → Bool) : Seq → ℕ
  | [] => 0
  | i::w => if hit i then 0 else (if watch i then 1 else 0) + misses hit watch w

def event (hit watch : ℕ → Bool) (k : ℕ) (w : Seq) : ℚ :=
  if k ≤ misses hit watch w then 1 else 0

def extra (block hit watch : ℕ → Bool) (k : ℕ) (w : Seq) : ℚ :=
  dur block w * event hit watch k w

lemma score_one (s : OrderWords.Strict r) (S : Points) :
    score r S (fun _ => 1) = 1 := by
  simpa [score,OrderWords.mass] using div_self (mass_pos s S).ne'

lemma score_mono (s : OrderWords.Strict r) {F G : Seq → ℚ} (h : ∀ w, F w ≤ G w) (S : Points) :
    score r S F ≤ score r S G :=
  div_le_div_of_nonneg_right (sum_le_sum (fun w _ => h w)) (mass_pos s S).le

lemma event_cons (hit watch : ℕ → Bool) (k i : ℕ) (w : Seq) :
    event hit watch (k+1) (i::w) ≤ event hit watch k w := by
  unfold event
  rw [misses]
  split_ifs <;> norm_num <;> omega

theorem unweighted (s : OrderWords.Strict r) (watch : ℕ → Bool) (ep : E ≤ 1)
    (bound : E ≤ stop r hit S) (k : ℕ) :
    score r S (event hit watch k) ≤ (1-E)^k := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    cases k with
    | zero =>
      have h : event hit watch 0 = fun _ => 1 := by funext w; simp [event]
      rw [h,score_one s,pow_zero]
    | succ k =>
      have p := pow_nonneg (sub_nonneg.mpr ep) k
      rcases S.eq_empty_or_nonempty with h|h
      · subst S
        rw [show score r ∅ (event hit watch (k+1)) = 0 by
          simp [score,nil_law,event,misses]]
        exact pow_nonneg (sub_nonneg.mpr ep) _
      rw [condition s h]
      calc
        _ ≤ ∑ i ∈ S, go r hit S i * (1-E)^k := by
          apply sum_le_sum
          intro i hi
          cases m : hit i with
          | true =>
            have z : (fun w => event hit watch (k+1) (i::w)) = fun _ => 0 := by
              funext w; simp [event,misses,m]
            simp [z,go,m,score]
          | false =>
            by_cases f : Free r S i
            · have u := bound.trans (stop_increases s hi f m)
              simp only [go,m,Bool.false_eq_true,ite_false]
              apply mul_le_mul_of_nonneg_left _ (first_nn s _ _)
              exact (score_mono s (event_cons hit watch k i) _).trans
                (ih _ (erase_ssubset hi) u k)
            · simp [go,m,first_zero f]
        _ ≤ _ := by
          rw [← sum_mul,sum_go s hit h,pow_succ',sub_mul,one_mul]
          linarith only [mul_le_mul_of_nonneg_right bound p]

theorem weighted (s : OrderWords.Strict r) (ep : E ≤ 1) (bound : E ≤ stop r hit S)
    (clear : ∀ i ∈ S, block i = false → hit i = false ∧ watch i = false) (k : ℕ) :
    (∑ w ∈ laws r S, extra block hit watch k w) ≤
      (1-E)^k * ∑ w ∈ laws r S, dur block w := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      simp [nil_law,dur,extra]
    rw [by_first s h,by_first s h,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨m,f⟩ := selected.mp hi
    cases b : block i with
    | true => simp [extra,dur,List.findIdx_cons,b]
    | false =>
      obtain ⟨n,w⟩ := clear i m b
      have u := bound.trans (stop_increases s m f n)
      have rec' := ih _ (erase_ssubset m) u (fun j hj => clear j (mem_erase.mp hj).2)
      have l := mul_le_mul_of_nonneg_right (unweighted s watch ep u k)
        (mass_pos s (S.erase i)).le
      rw [score_mul s] at l
      have d (v) : dur block (i::v) = dur block v + 1 := by
        simp [dur,List.findIdx_cons,b]
      have a (v) : extra block hit watch k (i::v) =
          extra block hit watch k v + event hit watch k v := by
        simp [extra,d,event,misses,n,w]
        split <;> simp
      simp only [a,d,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      unfold OrderWords.mass at l
      linarith only [l,rec']

end
end Aigner.Deletion
