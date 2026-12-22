module

public import Independent.Words

@[expose] public section

/-!
For a test on the letters of a uniform random extension, count the letters
through its first success. If it never succeeds, count one more than the
length. Inserting a minimum which fails the test increases this expectation
weakly. The proof uses the recursion on first letters for two different
tests. The auxiliary test detects the first successor of a specified point.
-/
namespace OrderWords
open Finset
open scoped Classical
noncomputable section

def startAt (hit : ℕ → Bool) (w : Seq) : ℚ := (w.findIdx hit : ℚ) + 1
def reach (r : Rel) (hit : ℕ → Bool) (S : Points) := score r S (startAt hit)
def step (r : Rel) (hit : ℕ → Bool) (S : Points) (i : ℕ) :=
  if hit i then 0 else reach r hit (S.erase i)

variable {r : Rel} {S T : Points} {x a : ℕ} {hit : ℕ → Bool}

lemma start_positive (s : Strict r) (hit : ℕ → Bool) (S : Points) :
    1 ≤ reach r hit S := by
  rw [reach,score,le_div_iff₀ (mass_pos s _),one_mul]
  simp only [startAt,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => Nat.cast_nonneg _))

lemma reach_nn (s : Strict r) (hit : ℕ → Bool) (S : Points) :
    0 ≤ reach r hit S := le_trans zero_le_one (start_positive s hit S)

lemma hit_walk (s : Strict r) (hit : ℕ → Bool) (S : Points) :
    reach r hit S = 1 + ∑ i ∈ S, first r S i * step r hit S i := by
  rcases S.eq_empty_or_nonempty with h|ne
  · rw [h]; simp [reach,score,mass,nil_law,startAt]
  have next (i : ℕ) :
      score r (S.erase i) (fun w => startAt hit (i::w)) = 1 + step r hit S i := by
    have pos := (mass_pos s (S.erase i)).ne'
    cases h : hit i with
    | true =>
      simp [startAt,score,List.findIdx_cons,h,step]
      exact div_self pos
    | false =>
      have e (w : Seq) : startAt hit (i::w) = 1 + startAt hit w := by
        simp [startAt,List.findIdx_cons,h,add_comm]
      unfold step
      rw [h,ite_eq_right (by decide : false ≠ true),reach,score,score]
      simp only [e,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,add_div]
      rw [show ((laws r (S.erase i)).card:ℚ) / mass r (S.erase i) = 1 from div_self pos]
  rw [reach,partition s ne]
  simp only [next,mul_add,mul_one,sum_add_distrib,dist s ne]

def successor (r : Rel) (a i : ℕ) := decide (r a i)

/-- The insertion slots before the first successor count the extensions in
which the extra minimum may be inserted. The recursion also covers a letter
with no successors. -/
theorem insert_count (s : Strict r) (ha : a ∉ S) (f : Free r S a) :
    mass r (insert a S) = mass r S * reach r (successor r a) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have fa : Free r (insert a S) a := by
      intro i hi
      rcases mem_insert.mp hi with rfl|m
      · exact s.irrefl _
      · exact f i m
    rw [split_mass s (insert_nonempty a S),sum_insert ha,ite_eq_left fa,erase_insert ha,
      hit_walk s,mul_add,mul_one,mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have ne : a ≠ j := by rintro rfl; exact ha hj
    have e : Free r (insert a S) j ↔ ¬ r a j ∧ Free r S j := by
      simp [Free]
    rw [e,erase_insert_of_ne ne]
    by_cases edge : r a j
    · simp [step,successor,edge]
    by_cases g : Free r S j
    · rw [ite_eq_left ⟨edge,g⟩,ih _ (erase_ssubset hj)
        (fun m => ha (mem_erase.mp m).2) (f.erase j),first_eq g,← mul_assoc,
        mul_div_cancel₀ _ (mass_pos s S).ne']
      simp [step,successor,edge]
    · simp [g,first_zero g]

lemma chance (s : Strict r) (hx : x ∈ S) (f : Free r S x) :
    first r S x = 1 / reach r (successor r x) (S.erase x) := by
  have e := insert_count s (notMem_erase x S) (f.erase x)
  rw [insert_erase hx] at e
  rw [first_eq f, e,← div_div]
  rw [div_self (mass_pos s _).ne']


private lemma compare_first (s : Strict r) (hx : x ∈ S) (ha : a ∉ S) (f : Free r S a)
    (ih : ∀ t : ℕ → Bool, t a = false →
      reach r t (S.erase x) ≤ reach r t (insert a (S.erase x))) :
    first r (insert a S) x ≤ first r S x := by
  by_cases g : Free r (insert a S) x
  · have old : Free r S x := fun i m => g i (mem_insert_of_mem m)
    have ne : a ≠ x := by rintro rfl; exact ha hx
    rw [chance s (mem_insert_of_mem hx) g,chance s hx old,erase_insert_of_ne ne]
    exact div_le_div_of_nonneg_left zero_le_one (lt_of_lt_of_le zero_lt_one (start_positive s _ _))
      (ih _ (by simp [successor,f x hx]))
  · rw [first_zero g]
    exact first_nn s _ _

/-- Adding a minimum which is not a hit cannot shorten the expected wait.
For each old first choice, charge the loss in its probability at the old
expected wait. These charges sum to exactly the contribution of the new
first choice. -/
theorem reach_up (s : Strict r) (ha : a ∉ S) (f : Free r S a) (miss : hit a = false) :
    reach r hit S ≤ reach r hit (insert a S) := by
  induction S using Finset.strongInductionOn generalizing a hit with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|ne
    · subst S
      rw [hit_walk s hit ∅,sum_empty,add_zero]
      exact start_positive s _ _
    have localBound (j : ℕ) (hj : j ∈ S) :
        first r S j * step r hit S j ≤
          first r (insert a S) j * step r hit (insert a S) j +
          (first r S j - first r (insert a S) j) * reach r hit S := by

      have out : a ∉ S.erase j := fun m => ha (mem_erase.mp m).2
      have smaller := compare_first s hj ha f (fun t m => ih _ (erase_ssubset hj) out (f.erase j) m)
      have nn := first_nn s (insert a S) j
      by_cases fr : Free r S j
      · have d : a ≠ j := by rintro rfl; exact ha hj
        have upper : step r hit S j ≤ reach r hit S := by
          unfold step
          cases h : hit j
          · have b := ih _ (erase_ssubset hj) (notMem_erase j S) (fr.erase j) h
            simpa [insert_erase hj] using b
          · simpa using reach_nn s hit S
        have more : step r hit S j ≤ step r hit (insert a S) j := by
          unfold step
          rw [erase_insert_of_ne d]
          split
          · exact le_rfl
          · exact ih _ (erase_ssubset hj) out (f.erase j) miss
        calc
          _ = first r (insert a S) j * step r hit S j +
                (first r S j - first r (insert a S) j) * step r hit S j := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left more nn)
            (mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr smaller))
      · have z := le_antisymm (smaller.trans_eq (first_zero fr)) nn
        simp [z,first_zero fr]
    have q := dist s (insert_nonempty a S)
    rw [sum_insert ha] at q
    have budget : (∑ j ∈ S, (first r S j - first r (insert a S) j)) =
        first r (insert a S) a := by
      rw [sum_sub_distrib,dist s ne]
      exact sub_eq_of_eq_add q.symm
    have bound := sum_le_sum localBound
    rw [sum_add_distrib,← sum_mul,budget,add_comm] at bound
    conv_lhs => rw [hit_walk s hit S]
    conv_rhs => rw [hit_walk s hit (insert a S),sum_insert ha]
    have pay : step r hit (insert a S) a = reach r hit S := by simp [step,miss,erase_insert ha]
    rw [pay]
    exact add_le_add le_rfl bound

theorem first_down (s : Strict r) (x : ℕ) (hx : x ∈ S) (ha : a ∉ S) (f : Free r S a) :
    first r (insert a S) x ≤ first r S x :=
  compare_first s hx ha f (fun _ m =>
    reach_up s (fun h => ha (mem_erase.mp h).2) (f.erase x) m)

structure Upper (r : Rel) (S T : Points) : Prop where
  sub : T ⊆ S
  closed : ∀ i ∈ T, ∀ j ∈ S, r i j → j ∈ T

lemma Upper.erase (up : Upper r S T) (out : a ∉ T) : Upper r (S.erase a) T :=
  ⟨fun _ hi => mem_erase.mpr ⟨fun e => out (e ▸ hi),up.sub hi⟩,
    fun i hi j hj => up.closed i hi j (mem_erase.mp hj).2⟩

theorem reach_mono (s : Strict r) (up : Upper r S T)
    (keep : ∀ j ∈ S, hit j = true → j ∈ T) : reach r hit T ≤ reach r hit S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases sub : S ⊆ T
    · rw [Subset.antisymm up.sub sub]
    have ne : (S \ T).Nonempty := by
      obtain ⟨j,hj,out⟩ := not_subset.mp sub
      exact ⟨j,mem_sdiff.mpr ⟨hj,out⟩⟩
    obtain ⟨a,m,f⟩ := exists_free s ne
    obtain ⟨ha,out⟩ := mem_sdiff.mp m
    have fr : Free r S a := by
      intro i hi edge
      exact f i (mem_sdiff.mpr ⟨hi,fun h => out (up.closed i h a ha edge)⟩) edge
    have miss : hit a = false := by
      cases h : hit a
      · rfl
      · exact (out (keep a ha h)).elim
    have t := reach_up s (notMem_erase a S) (fr.erase a) miss
    rw [insert_erase ha] at t
    exact (ih _ (erase_ssubset ha) (up.erase out)
      (fun i hi => keep i (mem_erase.mp hi).2)).trans t

end
end OrderWords
