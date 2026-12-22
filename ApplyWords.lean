module

public import Independent.Words
public import PreprintProofs.Aigner.Zero

@[expose] public section

/-! Relabel an arbitrary finite partial order by naturals and translate
its rank extensions into the permutation model used for deletion. -/
namespace Aigner.Words
open scoped Classical
open OrderWords
variable {P : Type} [Fintype P] [PartialOrder P]

noncomputable def label (x : P) := (Fintype.equivFin P x).val

omit [PartialOrder P] in
lemma label_inj : Function.Injective (label (P:=P)) :=
  fun _ _ h => (Fintype.equivFin P).injective (Fin.ext h)

def rel (P : Type) [Fintype P] [PartialOrder P] (i j : ℕ) :=
  ∃ x y : P, label x = i ∧ label y = j ∧ x < y

lemma strict_rel (P : Type) [Fintype P] [PartialOrder P] : OrderWords.Strict (rel P) := by
  constructor
  · rintro a ⟨x,y,h,k,l⟩
    exact l.ne (label_inj (h.trans k.symm))
  · rintro a b c ⟨x,y,h,k,l⟩ ⟨w,z,e,g,t⟩
    obtain rfl := label_inj (k.trans e.symm)
    exact ⟨x,z,h,g,l.trans t⟩

noncomputable def labels (P : Type) [Fintype P] := Finset.univ.image (label (P:=P))

omit [PartialOrder P] in
lemma mem_labels (x : P) : label x ∈ labels P :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

omit [PartialOrder P] in
lemma cards (P : Type) [Fintype P] : (labels P).card = Fintype.card P := by
  rw [labels,Finset.card_image_of_injective _ label_inj,Finset.card_univ]

noncomputable def word (g : Ranks P) := List.ofFn (fun j => label (g.symm j))

omit [PartialOrder P] in
lemma word_len (g : Ranks P) : (word g).length = Fintype.card P := List.length_ofFn

omit [PartialOrder P] in
lemma word_nd (g : Ranks P) : (word g).Nodup :=
  List.nodup_ofFn.mpr (label_inj.comp g.symm.injective)

omit [PartialOrder P] in
lemma index (g : Ranks P) (x : P) : (word g).idxOf (label x) = (g x).val := by
  have b : (g x).val < (word g).length := by rw [word_len]; exact (g x).isLt
  have e := (word_nd g).idxOf_getElem (g x).val b
  simpa only [word,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply] using e

lemma in_laws {g : Ranks P} (hg : g ∈ extensions P) :
    word g ∈ laws (rel P) (labels P) := by
  refine form.mpr ⟨word_nd g,?_,?_⟩
  · intro i
    rw [word,List.mem_ofFn,labels,Finset.mem_image]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨g.symm j,Finset.mem_univ _,rfl⟩
    · rintro ⟨x,_,rfl⟩
      exact ⟨g x,by rw [g.symm_apply_apply]⟩
  · rw [word,List.pairwise_ofFn]
    rintro i j lt ⟨x,y,hx,hy,hxy⟩
    obtain rfl := label_inj hx
    obtain rfl := label_inj hy
    have := (mem_extensions.mp hg) hxy
    rw [g.apply_symm_apply,g.apply_symm_apply] at this
    exact lt.asymm this

omit [PartialOrder P] in
lemma word_inj : Function.Injective (word (P:=P)) := by
  intro f g h
  apply Equiv.ext
  intro u
  exact Fin.ext ((index f u).symm.trans (h.symm ▸ index g u))

lemma onto {w : Seq} (hw : w ∈ laws (rel P) (labels P)) :
    ∃ g ∈ extensions P, word g = w := by
  have len : w.length = Fintype.card P := (OrderWords.length hw).trans (cards P)
  have mem (x : P) : label x ∈ w := (inside hw).mpr (mem_labels x)
  let F : P → Fin (Fintype.card P) :=
    fun x => ⟨w.idxOf (label x),(List.idxOf_lt_length_iff.mpr (mem x)).trans_eq len⟩
  have inj : Function.Injective F := fun x _ e =>
    label_inj ((List.idxOf_inj (mem x)).mp (congrArg Fin.val e))
  have bi := (Fintype.bijective_iff_injective_and_card F).mpr ⟨inj,(Fintype.card_fin _).symm⟩
  let g := Equiv.ofBijective F bi
  refine ⟨g,mem_extensions.mpr ?_,?_⟩
  · intro x y lt
    exact ordered (strict_rel P) hw (mem x) (mem y) ⟨x,y,rfl,rfl,lt⟩
  · apply List.ext_getElem ((word_len g).trans len.symm)
    intro i hi hi'
    simp only [word,List.getElem_ofFn]
    let j : Fin (Fintype.card P) := ⟨i,hi'.trans_eq len⟩
    have h : w.idxOf (label (g.symm j)) = i := congrArg Fin.val (g.apply_symm_apply j)
    exact (List.idxOf_inj (mem (g.symm j))).mp (h.trans ((nd hw).idxOf_getElem i hi').symm)

theorem sum_words (F : Seq → ℚ) :
    ∑ g ∈ extensions P, F (word g) = ∑ w ∈ laws (rel P) (labels P), F w :=
  Finset.sum_bij (fun g _ => word g) (fun _ hg => in_laws hg)
    (fun _ _ _ _ h => word_inj h) (fun _ hw => by obtain ⟨g,hg,e⟩ := onto hw; exact ⟨g,hg,e⟩) (fun _ _ => rfl)

theorem word_count (P : Type) [Fintype P] [PartialOrder P] :
    ((extensions P).card:ℚ) = OrderWords.mass (rel P) (labels P) := by
  simpa [OrderWords.mass] using sum_words (P:=P) (fun _ => 1)

end Aigner.Words
