module

public import ApplyDeletion
public import ApplyWords

@[expose] public section

/-! Agreement of the two definitions of the first hitting time.
This transfers the estimates from natural-number lists to the
extension law of an arbitrary finite partial order. -/
namespace Aigner.Runs
open scoped Classical
open Aigner.Words
open OrderWords
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop}

noncomputable def target (R : P → Prop) (c : P) (i : ℕ) :=
  decide (∃ u : Subtype R, label u = i ∧ c < u.val)

lemma target_false {u : Subtype R} {c : P} :
    target R c (label u) = false ↔ ¬ c < u.val := by
  rw [target,decide_eq_false_iff_not]
  constructor
  · exact fun h lt => h ⟨u,rfl,lt⟩
  rintro h ⟨v,e,lt⟩
  obtain rfl := label_inj e
  exact h lt

lemma find_run (c : P) (g : Ranks (Subtype R)) :
    (word g).findIdx (target R c) = run c g := by
  suffices q : ∀ i, i < (word g).findIdx (target R c) ↔ i < run c g by
    exact le_antisymm (le_of_not_gt (fun h => ((q _).mp h).false))
      (le_of_not_gt (fun h => ((q _).mpr h).false))
  intro i
  rw [List.lt_findIdx_iff,run_spec]
  constructor
  · rintro ⟨lt,h⟩
    rw [word_len] at lt
    refine ⟨g.symm ⟨i,lt⟩,by simp,?_⟩
    intro v cv
    by_contra! le
    have a := h (g v).val le
    simp only [word,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply] at a
    exact (target_false.mp a) cv
  · rintro ⟨u,hu,h⟩
    have hi : i < Fintype.card (Subtype R) := hu ▸ (g u).isLt
    refine ⟨by rw [word_len]; exact hi,?_⟩
    intro j le
    simp only [word,List.getElem_ofFn]
    apply target_false.mpr
    intro cv
    have lt := h _ cv
    rw [g.apply_symm_apply] at lt
    exact lt.not_ge le

noncomputable def total (R : P → Prop) (c : P) := ∑ g ∈ extensions (Subtype R), run c g
noncomputable def used (R : P → Prop) (c : P) :=
  ((extensions (Subtype R)).filter (fun g => run c g ≠ 0)).card

lemma dur_total (R : P → Prop) (c : P) :
    (total R c:ℚ) = ∑ w ∈ laws (rel (Subtype R)) (labels (Subtype R)),
      Deletion.dur (target R c) w := by
  rw [← sum_words,total]
  simp only [Deletion.dur,find_run,Nat.cast_sum]

lemma used_total (R : P → Prop) (c : P) :
    (used R c:ℚ) = ∑ w ∈ laws (rel (Subtype R)) (labels (Subtype R)),
      Deletion.active (target R c) w := by
  rw [← sum_words,used]
  simp only [Deletion.active,find_run]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro g _
  split <;> simp_all

lemma moment_total (R : P → Prop) (c : P) :
    (moment R c:ℚ) = ∑ w ∈ laws (rel (Subtype R)) (labels (Subtype R)),
      Deletion.moment (target R c) w := by
  rw [← sum_words,moment]
  simp only [Deletion.moment,Deletion.dur,find_run,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one]

lemma from_deletion (R : P → Prop) (c : P) {t : ℚ}
    (ht : t*((extensions (Subtype R)).card:ℚ) = total R c) :
    (total R c:ℚ) ≤ (1+t)*used R c ∧
    (moment R c:ℚ) ≤ 2*(1+t)*total R c := by
  have sp := strict_rel (Subtype R)
  have he : reach (rel (Subtype R)) (target R c) (labels (Subtype R)) = 1+t := by
    apply mul_right_cancel₀ (mass_pos sp (labels (Subtype R))).ne'
    rw [Deletion.reach_sum sp,← dur_total,← word_count]
    linarith only [ht]
  rw [← he,moment_total,dur_total,used_total]
  exact ⟨Deletion.first_bound sp _ _,Deletion.moment_bound sp _ _⟩

end Aigner.Runs
