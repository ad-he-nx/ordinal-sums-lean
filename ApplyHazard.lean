module

public import ApplyWait

@[expose] public section

/-! Interpretation of the stopping tests in R. The target set is X
or Y and W is disjoint from both. The launch rate is at least E. -/
namespace Aigner.Runs
open Finset OrderWords Aigner.Deletion Aigner.Words
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {x y z : P}

def mark {T : Type} [Fintype T] (A : T → Prop) (i : ℕ) :=
  decide (∃ u, label u = i ∧ A u)

lemma marked {T : Type} [Fintype T] {A : T → Prop} {u : T} :
    mark A (label u) = true ↔ A u := by
  rw [mark,decide_eq_true_iff]
  exact ⟨fun ⟨v,e,h⟩ => label_inj e ▸ h,fun h => ⟨u,rfl,h⟩⟩

lemma launch (R : P → Prop) (c : P) {t : ℚ} (p : 0 ≤ t)
    (ht : t*(extensions (Subtype R)).card = total R c) :
    Rank.runRatio t ≤ stop (rel (Subtype R)) (mark (candidate R c)) (labels (Subtype R)) := by
  let S := labels (Subtype R)
  let r := rel (Subtype R)
  have s := strict_rel (Subtype R)
  have he := run_mean R c ht
  have b : stop r (target R c) S * (1+t) ≤ 1 := by
    rcases lt_or_eq_of_le (stop_le s (target R c) S) with h|h
    · rw [← he]; exact (strict_stop s h).le
    · rw [← he,immediate s h,mul_one]; exact h.le
  rcases S.eq_empty_or_nonempty with h|h
  · have eq : reach r (target R c) S = 1 := by
      rw [h]; simp [reach,score,nil_law,startAt,OrderWords.mass]
    change reach r (target R c) S = 1+t at he
    have z : t = 0 := by linarith
    rw [z,Rank.runRatio,zero_div]; exact stop_nonneg s _ _
  have both : stop r (target R c) S + stop r (mark (candidate R c)) S = 1 := by
    rw [stop,stop,← sum_add_distrib,← OrderWords.dist s h]
    apply sum_congr rfl
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    change _ = first r S (label u)
    by_cases k : Free r S (label u)
    · have m := (label_free u).mp k
      by_cases w : c < u.val
      · have no : mark (candidate R c) (label u) ≠ true :=
          fun g => (marked.mp g).2 w
        have yes : target R c (label u) = true :=
          Bool.eq_true_of_not_eq_false (fun g => (target_false.mp g) w)
        simp [yes,no]
      · simp [target_false.mpr w,marked.mpr (show candidate R c u from ⟨m,w⟩)]
    · simp [first_zero k]
  unfold Rank.runRatio
  apply (div_le_iff₀ (by linarith : 0 < 1+t)).mpr
  change t ≤ stop r (mark (candidate R c)) S * (1+t)
  linarith only [b,congrArg (fun q : ℚ => q * (1+t)) both]

/-- On the opposite run no marked point and no watched point can occur. -/
lemma clear_run (o : Opening x y z) (e : EqualStarts x y z)
    {c d : P} (kinds : (c=z ∧ d=y) ∨ (c=y ∧ d=z))
    (W : Finset (Rem x y z)) (later : ∀ u ∈ W, y < u.val ∧ z < u.val) :
    ∀ i ∈ labels (Rem x y z), target (rest x y z) d i = false →
      mark (candidate (rest x y z) c) i = false ∧
        mark (fun u : Rem x y z => u ∈ W) i = false := by
  intro i hi n
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  have nd := target_false.mp n
  obtain ⟨a,b,t⟩ := u.property
  have q := (o.successors e _ a b).2 t
  constructor
  · apply Bool.eq_false_iff.mpr
    intro g
    have nc := (marked.mp g).2
    rcases kinds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact q.elim nd nc
    · exact q.elim nc nd
  · apply Bool.eq_false_iff.mpr
    intro g
    have l := later u (marked.mp g)
    exact nd (kinds.elim (fun h => h.2.symm ▸ l.1) (fun h => h.2.symm ▸ l.2))

lemma no_survival (R : P → Prop) (c : P) (watch : ℕ → Bool) (k : ℕ)
    (w : Seq) (m : w ∈ laws (rel (Subtype R)) (labels (Subtype R))) :
    extra (target R c) (mark (candidate R c)) watch (k+1) w = 0 := by
  cases w with
  | nil => simp [extra,dur]
  | cons i w =>
    obtain ⟨hi,f,_⟩ := (OrderWords.start (strict_rel (Subtype R))).mp m
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    cases t : target R c (label u) with
    | true => simp [extra,dur,List.findIdx_cons,t]
    | false =>
      have h : candidate R c u := ⟨(label_free u).mp f,target_false.mp t⟩
      simp [extra,event,misses,marked.mpr h]

end
end Aigner.Runs
