module

public import ApplySurvival

@[expose] public section

/-! No probabilistic statement is needed for this part. In a fixed
extension count the forced points before each watched point, including
at most one extra point from each kind. -/
namespace Aigner.Runs
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
variable {R : P → Prop}

def ahead (A : Subtype R → Prop) (u : Subtype R) (f : Ranks P) :=
  univ.filter fun v => A v ∧ f v.val < f u.val
def skipAll (A : Subtype R → Prop) (u : Subtype R) (f : Ranks P) : ℕ :=
  if ∀ v, A v → f u.val < f v.val then 1 else 0
def prior (W : Finset (Subtype R)) (u : Subtype R) (f : Ranks P) :=
  W.filter fun v => f v.val < f u.val

omit [PartialOrder P] in
lemma charge (A : Subtype R → Prop) (u : Subtype R) (f : Ranks P) (n : ¬ A u) :
    1 ≤ (ahead A u f).card + skipAll A u f := by
  unfold skipAll
  split
  · omega
  next h =>
    push Not at h
    obtain ⟨v,hv,l⟩ := h
    have d : v.val ≠ u.val := fun eq => n ((Subtype.ext eq : v = u) ▸ hv)
    exact (show 1 ≤ (ahead A u f).card from
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv,lt_of_le_of_ne l (f.injective.ne d)⟩⟩)
      |>.trans (Nat.le_add_right _ _)

lemma ranks_ge (o : Opening x y z) {f : Ranks P} {u : Rem x y z}
    (S : Finset (Rem x y z)) (low : ∀ i ∈ S, f i.val < f u.val)
    (ux : f x < f u.val) (uy : f y < f u.val) (uz : f z < f u.val) :
    S.card + 4 ≤ rank u.val f := by
  let Z := S.image Subtype.val
  have ix : x ∉ Z := by
    intro h; obtain ⟨i,_,q⟩ := mem_image.mp h; exact i.property.1 q
  have iy : y ∉ insert x Z := by
    intro h
    obtain ⟨i,_,q⟩ := mem_image.mp ((mem_insert.mp h).resolve_left o.xy.symm)
    exact i.property.2.1 q
  have iz : z ∉ insert y (insert x Z) := by
    intro h
    have a := (mem_insert.mp h).resolve_left o.yz.symm
    obtain ⟨i,_,q⟩ := mem_image.mp ((mem_insert.mp a).resolve_left o.xz.ne.symm)
    exact i.property.2.2 q
  let D := insert z (insert y (insert x Z))
  have sub : D.image (fun i => (f i).val) ⊆ range (f u.val).val := by
    intro j h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    apply mem_range.mpr
    apply Fin.lt_def.mp
    simp only [D,mem_insert] at hi
    rcases hi with rfl|rfl|rfl|m
    · exact uz
    · exact uy
    · exact ux
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    exact low v hv
  have b := card_le_card sub
  rw [card_range,card_image_of_injective D (show Function.Injective (fun i => (f i).val) from Fin.val_injective.comp f.injective)] at b
  unfold D at b
  rw [card_insert_of_notMem iz,card_insert_of_notMem iy,card_insert_of_notMem ix] at b
  unfold Z at b
  rw [card_image_of_injective _ Subtype.val_injective] at b
  unfold rank
  omega

lemma one_rank (o : Opening x y z) (e : EqualStarts x y z)
    (W : Finset (Rem x y z)) (later : ∀ u ∈ W, y < u.val ∧ z < u.val)
    {f : Ranks P} (hf : f ∈ extensions P) {u : Rem x y z} (m : u ∈ W) :
    (prior W u f).card + 6 ≤ rank u.val f +
      skipAll (candidate (rest x y z) z) u f + skipAll (candidate (rest x y z) y) u f := by
  let A := candidate (rest x y z) z
  let B' := candidate (rest x y z) y
  let X := ahead A u f
  let Y := ahead B' u f
  let Q := prior W u f
  have dx : Disjoint Q X := by
    refine disjoint_left.mpr fun v q h => ?_
    exact (mem_filter.mp h).2.1.2 (later v (mem_filter.mp q).1).2
  have dy : Disjoint (Q ∪ X) Y := by
    refine disjoint_left.mpr fun v q h => ?_
    rcases mem_union.mp q with t|t
    · exact (mem_filter.mp h).2.1.2 (later v (mem_filter.mp t).1).1
    · exact different_kind o e (mem_filter.mp t).2.1 (mem_filter.mp h).2.1 rfl
  have low (v : Rem x y z) (q : v ∈ Q ∪ X ∪ Y) : f v.val < f u.val := by
    rcases mem_union.mp q with t|t
    · rcases mem_union.mp t with p|p
      · exact (mem_filter.mp p).2
      · exact (mem_filter.mp p).2.2
    · exact (mem_filter.mp t).2.2
  have mono := mem_extensions.mp hf
  have b := ranks_ge o _ low (mono (o.xz.trans (later u m).2)) (mono (later u m).1)
    (mono (later u m).2)
  rw [card_union_of_disjoint dy,card_union_of_disjoint dx] at b
  have l := charge A u f (fun w => w.2 (later u m).2)
  have r := charge B' u f (fun w => w.2 (later u m).1)
  change Q.card + 6 ≤ rank u.val f + skipAll A u f + skipAll B' u f
  unfold X Y at b
  omega

end
end Aigner.Runs
