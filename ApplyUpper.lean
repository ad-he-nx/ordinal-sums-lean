module

public import ApplyFirstBound

@[expose] public section

/-! Uniform extension ranks on a subset, using the original labels.
If every point of an upper set is blocked for two choices, the
expected rank on the upper set drops by at least two. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical
noncomputable section
variable {r : Rel} {S T : Points} {x : ℕ}

lemma wait_step (s : OrderWords.Strict r) (sub : T ⊆ S) (hx : x ∈ T)
    (block : ∀ i ∈ T, ¬ Free r S i) {bound : ℚ}
    (le : ∀ i ∈ S, Free r S i → i ∉ T → bound ≤ height r (S.erase i) x) :
    1+bound ≤ height r S x := by
  have m := sub hx
  have h : ∑ i ∈ S.erase x, first r S i = 1 := by
    rw [first_other s m,first_zero (block x hx),sub_zero]
  rw [height_rec s m]
  apply add_le_add le_rfl
  conv_lhs => rw [← one_mul bound,← h,sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases f : Free r S i
  · exact mul_le_mul_of_nonneg_left (le i (mem_erase.mp hi).2 f (fun w => block i w f))
      (first_nn s _ _)
  · rw [first_zero f,zero_mul,zero_mul]

lemma two_wait (s : OrderWords.Strict r) (up : Upper r S T) (hx : x ∈ T)
    (block : ∀ i ∈ T, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ r a i ∧ r b i) :
    2 + height r T x ≤ height r S x := by
  rw [show (2:ℚ) = 1+1 by norm_num,add_assoc]
  apply wait_step s up.sub hx
  · intro i hi f
    obtain ⟨a,ma,_,_,_,ha,_⟩ := block i hi
    exact f a ma ha
  intro i _ _ out
  apply wait_step s (up.erase out).sub hx
  · intro j hj f
    obtain ⟨a,ma,b,mb,d,ha,hb⟩ := block j hj
    by_cases q : a = i
    · exact f b (mem_erase.mpr ⟨d.symm.trans_eq q,mb⟩) hb
    · exact f a (mem_erase.mpr ⟨q,ma⟩) ha
  intro j _ _ out'
  apply reach_mono s ((up.erase out).erase out')
  intro k _ h
  have q : k = x := beq_iff_eq.mp h
  exact q.symm ▸ hx

end
end Aigner.Deletion

namespace Aigner.Words
open OrderWords Aigner.Deletion
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop}

def subsetLabels (R : P → Prop) : Points := Finset.univ.image (fun i : Subtype R => label i.val)
def subword (g : Ranks (Subtype R)) := List.ofFn (fun j => label (g.symm j).val)

omit [PartialOrder P] in
lemma sub_mem (x : Subtype R) : label x.val ∈ subsetLabels R :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

omit [PartialOrder P] in
lemma sub_inj : Function.Injective (fun i : Subtype R => label i.val) :=
  label_inj.comp Subtype.val_injective

omit [PartialOrder P] in
lemma sub_index (g : Ranks (Subtype R)) (u : Subtype R) :
    (subword g).idxOf (label u.val) = (g u).val := by
  have b : (g u).val < (subword g).length := by simp [subword]
  have nd : (subword g).Nodup := List.nodup_ofFn.mpr (sub_inj.comp g.symm.injective)
  simpa only [subword,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
    using nd.idxOf_getElem (g u).val b

lemma sub_laws {g : Ranks (Subtype R)} (hg : g ∈ extensions (Subtype R)) :
    subword g ∈ laws (rel P) (subsetLabels R) := by
  refine form.mpr ⟨List.nodup_ofFn.mpr (sub_inj.comp g.symm.injective),?_,?_⟩
  · intro i
    rw [subword,List.mem_ofFn,subsetLabels,Finset.mem_image]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨g.symm j,Finset.mem_univ _,rfl⟩
    · rintro ⟨u,_,rfl⟩
      exact ⟨g u,by rw [g.symm_apply_apply]⟩
  · rw [subword,List.pairwise_ofFn]
    rintro i j lt ⟨x,y,hx,hy,hxy⟩
    obtain rfl := label_inj hx
    obtain rfl := label_inj hy
    have := (mem_extensions.mp hg) (show g.symm j < g.symm i from hxy)
    rw [g.apply_symm_apply,g.apply_symm_apply] at this
    exact lt.asymm this

lemma sub_onto {w : Seq} (hw : w ∈ laws (rel P) (subsetLabels R)) :
    ∃ g ∈ extensions (Subtype R), subword g = w := by
  have len : w.length = Fintype.card (Subtype R) := by
    rw [OrderWords.length hw,subsetLabels,Finset.card_image_of_injective _ sub_inj,Finset.card_univ]
  have mem (x : Subtype R) : label x.val ∈ w := (inside hw).mpr (sub_mem x)
  let F : Subtype R → Fin (Fintype.card (Subtype R)) :=
    fun x => ⟨w.idxOf (label x.val),(List.idxOf_lt_length_iff.mpr (mem x)).trans_eq len⟩
  have inj : Function.Injective F := fun x _ e =>
    sub_inj ((List.idxOf_inj (mem x)).mp (congrArg Fin.val e))
  have bi := (Fintype.bijective_iff_injective_and_card F).mpr ⟨inj,(Fintype.card_fin _).symm⟩
  let g := Equiv.ofBijective F bi
  refine ⟨g,mem_extensions.mpr ?_,?_⟩
  · intro x y lt
    exact ordered (strict_rel P) hw (mem x) (mem y) ⟨x.val,y.val,rfl,rfl,lt⟩
  · apply List.ext_getElem (show (subword g).length = w.length by simp [subword,len])
    intro i hi hi'
    simp only [subword,List.getElem_ofFn]
    let j : Fin (Fintype.card (Subtype R)) := ⟨i,hi'.trans_eq len⟩
    have h : w.idxOf (label (g.symm j).val) = i := congrArg Fin.val (g.apply_symm_apply j)
    exact (List.idxOf_inj (mem (g.symm j))).mp (h.trans ((nd hw).idxOf_getElem i hi').symm)

theorem sub_sum (F : Seq → ℚ) :
    ∑ g ∈ extensions (Subtype R), F (subword g) =
      ∑ w ∈ laws (rel P) (subsetLabels R), F w := by
  refine Finset.sum_bij (fun g _ => subword g) (fun _ hg => sub_laws hg) ?_ ?_ (fun _ _ => rfl)
  · intro f _ g _ he
    apply Equiv.ext
    intro u
    exact Fin.ext ((sub_index f u).symm.trans (he.symm ▸ sub_index g u))
  · intro w hw
    obtain ⟨g,hg,e⟩ := sub_onto hw
    exact ⟨g,hg,e⟩

theorem sub_height (u : Subtype R) :
    height (rel P) (subsetLabels R) (label u.val) = Runs.meanRank u := by
  have card : ((extensions (Subtype R)).card:ℚ) = OrderWords.mass (rel P) (subsetLabels R) := by
    simpa [OrderWords.mass] using sub_sum (R:=R) (fun _ => 1)
  have eq (w : Seq) : w.findIdx (atPoint (label u.val)) = w.idxOf (label u.val) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.findIdx_cons,List.idxOf_cons,ih]
      simp [atPoint]
  rw [height,reach,score,← sub_sum,← card]
  simp only [startAt,eq,sub_index,Runs.meanRank,Runs.mass,Runs.rank,Nat.cast_sum,
    Nat.cast_add,Nat.cast_one]

end
end Aigner.Words
