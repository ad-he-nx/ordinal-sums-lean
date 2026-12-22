module

public import ApplyUpper

@[expose] public section

/-! A rank comparison under deletion of an arbitrary initial ideal.
The extension on each side has its own uniform law. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical

private theorem wait_many {r : Rel} {S T : Points} {x : ℕ} (s : OrderWords.Strict r)
    (up : Upper r S T) (hx : x ∈ T) (k : ℕ)
    (block : ∀ i ∈ T, ∃ B : Points, B ⊆ S ∧ k ≤ B.card ∧ ∀ j ∈ B, r j i) :
    (k : ℚ) + height r T x ≤ height r S x := by
  induction k generalizing S with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    apply reach_mono s up
    intro j _ h
    have q : j = x := beq_iff_eq.mp h
    exact q.symm ▸ hx
  | succ k ih =>
    rw [Nat.cast_succ,add_comm (k:ℚ),add_assoc]
    apply wait_step s up.sub hx
    · intro i hi f
      obtain ⟨B,hB,sz,below⟩ := block i hi
      obtain ⟨a,ma⟩ := card_pos.mp (by omega : 0 < B.card)
      exact f a (hB ma) (below a ma)
    intro a _ _ out
    apply ih (up.erase out)
    intro i hi
    obtain ⟨B,hB,sz,below⟩ := block i hi
    refine ⟨B.erase a,erase_subset_erase a hB,?_,fun j hj => below j (mem_erase.mp hj).2⟩
    by_cases ma : a ∈ B
    · rw [card_erase_of_mem ma]
      omega
    · rw [erase_eq_of_notMem ma]
      omega

open Aigner.Words
variable {P : Type} [Fintype P] [PartialOrder P]

/-- Every retained point has at least k predecessors in the original order.
The retained points form an upper set. -/
theorem upper_rank (R : P → Prop) (upper : ∀ a b, R a → a < b → R b)
    (k : ℕ) (pred : ∀ v, R v → k ≤ (univ.filter (fun a => a < v)).card)
    (u : Subtype R) : (k : ℚ) + Runs.meanRank u ≤ Runs.meanRank u.val := by
  rw [← sub_height u,← Runs.height_point u.val]
  have up : Upper (rel P) (labels P) (subsetLabels R) := by
    constructor
    · rintro j m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact mem_labels _
    intro i hi j _ edge
    obtain ⟨w,_,rfl⟩ := mem_image.mp hi
    obtain ⟨a,b,ha,rfl,lt⟩ := edge
    obtain rfl := label_inj ha
    exact sub_mem (R:=R) ⟨b,upper _ _ w.property lt⟩
  apply wait_many (strict_rel P) up (sub_mem u)
  intro i hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  refine ⟨(univ.filter (fun a => a < v.val)).image label,?_,?_,?_⟩
  · intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact mem_labels _
  · rw [card_image_of_injective _ label_inj]
    exact pred v.val v.property
  · intro j hj
    obtain ⟨a,ma,rfl⟩ := mem_image.mp hj
    exact ⟨a,v.val,rfl,rfl,(mem_filter.mp ma).2⟩

end Aigner.Deletion
