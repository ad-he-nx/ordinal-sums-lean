module

public import ApplySelect
public import ApplyFive
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Section 4. The conclusion used for closing
prefixes at eight. The hypotheses are the weak comparison and rank
estimates from §2.1 and the form of the opening. -/
namespace Aigner.Runs
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

private lemma combine_five (E h s : ℚ) (lo : net E ≤ s)
    (hi : s + (∑ i ∈ Icc (4:ℕ) 8, Rank.L (8-i:ℕ)) ≤ 5*h) : Rank.H E ≤ h := by
  have formula : (∑ i ∈ Icc (4:ℕ) 8, Rank.L (8-i:ℕ)) =
      Rank.L 4+Rank.L 3+Rank.L 2+Rank.L 1+Rank.L 0 := by decide +kernel
  rw [formula] at hi
  unfold net loss at lo
  unfold Rank.H Rank.term
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,Nat.cast_zero,Nat.cast_one]
  linarith only [lo,hi]

lemma Early.eq_four (a : Early x y z idx) (o : Opening x y z)
    (p : Rem x y z) (hp : idx p.val = 8)
    (no : ∀ i : Rem x y z, special x y z i → 8 < idx i.val) :
    Rank.H (Rank.runRatio (t x y z)) ≤ meanRank p.val := by
  let W := univ.filter (fun v : Rem x y z => 4 ≤ idx v.val ∧ idx v.val ≤ 8)
  let code := fun v : Rem x y z => idx v.val
  have inj : Function.Injective code := a.inj.comp Subtype.val_injective
  have eq : W.image code = Icc (4:ℕ) 8 := by
    ext i
    rw [mem_image,mem_Icc]
    constructor
    · rintro ⟨v,m,rfl⟩
      have q := (mem_filter.mp m).2
      unfold code
      omega
    · rintro ⟨l,r⟩
      obtain ⟨v,hv⟩ := a.reach_label p.val l (by omega)
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩,hv⟩
  have n : W.card = 5 := by rw [← card_image_of_injective _ inj,eq]; decide +kernel
  have later (u : Rem x y z) (hu : u ∈ W) : y < u.val ∧ z < u.val :=
    a.all_above u (fun i h => ((mem_filter.mp hu).2.2).trans_lt (no i h))
  apply combine_five _ _ _ (five_mean o (a.eq_start o) W n later)
  rw [← eq,sum_image inj.injOn,← sum_add_distrib]
  calc
    _ ≤ ∑ _v ∈ W, meanRank p.val := by
      apply sum_le_sum
      intro v hv
      have le := (mem_filter.mp hv).2.2
      have d := a.span v.val p.val (by omega)
      rw [hp] at d
      exact d
    _ = _ := by rw [sum_const,nsmul_eq_mul,n]; norm_num

theorem Early.by_eight (a : Early x y z idx) (o : Opening x y z)
    (b : AtMost P (1/3)) (pos : 0 < t x y z) :
    ∃ u : Rem x y z, special x y z u ∧ idx u.val ≤ 8 := by
  obtain ⟨u,v,w,l,m,n,uv,vw,low⟩ := a.three o b pos
  refine ⟨u,l,?_⟩
  apply Rank.occurs_by_eight (indexedRank idx) (a.mean_gt o b pos).le
    (t_le_one o (a.eq_start o)) uv vw (a.limits o n).2 _ (a.common o l m n uv vw low)
  intro big
  obtain ⟨q,hq⟩ := a.reach_label (k:=8) u.val (by decide) big.le
  rw [← hq,a.at_label]
  exact a.eq_four o q hq (fun i h => big.trans_le (low i h))

/-- The non-split case must have a point of mask 3 or 5 by label 8. -/
theorem Early.split_or_eight (a : Early x y z idx) (o : Opening x y z)
    (b : AtMost P (1/3)) :
    (∀ v, rest x y z v → x < v ∧ y < v ∧ z < v) ∨
    (∃ u : Rem x y z, idx u.val ≤ 8 ∧
      ((∀ v, v < u.val ↔ v = x ∨ v = y) ∨ (∀ v, v < u.val ↔ v = x ∨ v = z))) := by
  rcases lt_or_eq_of_le (t_pos x y z) with pos|zero
  · obtain ⟨u,sp,le⟩ := a.by_eight o b pos
    exact .inr ⟨u,le,mask_of o (a.eq_start o) sp⟩
  exact .inl (splits o (a.eq_start o) zero.symm)

end Aigner.Runs
