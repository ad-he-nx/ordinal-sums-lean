module

public import ApplyHazard

@[expose] public section

/-! Translate between the stopping recursion on words and the
number of watched points lying below every hit in an extension. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical

lemma miss_card (hit watch : ℕ → Bool) (w : Seq) (hw : w.Nodup) :
    misses hit watch w =
      (w.toFinset.filter fun i => watch i = true ∧ w.idxOf i < w.findIdx hit).card := by
  induction w with
  | nil => simp [misses]
  | cons i w ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp hw
    cases t : hit i with
    | true => simp [misses,t,List.findIdx_cons]
    | false =>
      have q : (w.toFinset.filter fun j =>
          watch j = true ∧ (i::w).idxOf j < (i::w).findIdx hit) =
          w.toFinset.filter fun j => watch j = true ∧ w.idxOf j < w.findIdx hit := by
        apply filter_congr
        intro j hj
        have d : i ≠ j := fun eq => ne (eq.symm ▸ List.mem_toFinset.mp hj)
        simp [List.findIdx_cons,t,d]
      rw [misses,t,ite_eq_right (by decide : false ≠ true),ih nd,List.toFinset_cons,
        filter_insert,q]
      cases a : watch i <;> simp [List.findIdx_cons,t,a,ne,add_comm]

end Aigner.Deletion

namespace Aigner.Runs
open Aigner.Words Aigner.Deletion Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P]

def earlier (A : P → Prop) (W : Finset P) (g : Ranks P) :=
  W.filter fun u => ∀ v, A v → g u < g v

lemma less_find (A : P → Prop) (g : Ranks P) (u : P) :
    (word g).idxOf (label u) < (word g).findIdx (mark A) ↔
      ∀ v, A v → g u < g v := by
  rw [index,List.lt_findIdx_iff]
  constructor
  · rintro ⟨_,none⟩ v hv
    by_contra! h
    have q := none (g v).val h
    simp only [word,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply] at q
    exact (Bool.eq_false_iff.mp q) (marked.mpr hv)
  intro early
  refine ⟨by rw [word_len]; exact (g u).isLt,?_⟩
  intro j hj
  simp only [word,List.getElem_ofFn]
  apply Bool.eq_false_iff.mpr
  intro h
  have t := early _ (marked.mp h)
  rw [g.apply_symm_apply] at t
  exact (Fin.lt_def.mp t).not_ge hj

lemma word_misses (A : P → Prop) (W : Finset P) (g : Ranks P) :
    misses (mark A) (mark (fun i => i ∈ W)) (word g) = (earlier A W g).card := by
  rw [miss_card _ _ _ (word_nd g)]
  have eq : (word g).toFinset = labels P := by
    ext i
    rw [List.mem_toFinset,word,List.mem_ofFn,labels,mem_image]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨g.symm j,mem_univ _,rfl⟩
    · rintro ⟨u,_,rfl⟩
      exact ⟨g u,by rw [g.symm_apply_apply]⟩
  rw [eq,← card_image_of_injective (earlier A W g) label_inj]
  congr 1
  apply Finset.ext
  intro i
  constructor
  · rintro h
    obtain ⟨m,a,b⟩ := mem_filter.mp h
    obtain ⟨u,_,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨marked.mp a,(less_find A g u).mp b⟩,rfl⟩
  · intro h
    obtain ⟨u,q,rfl⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_filter.mp q
    exact mem_filter.mpr ⟨mem_labels u,marked.mpr a,(less_find A g u).mpr b⟩

end
end Aigner.Runs
