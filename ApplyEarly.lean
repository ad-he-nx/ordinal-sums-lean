module

public import ApplyPred

@[expose] public section

/-! Exact hypotheses on the weak-balance labelling used below.
They are separated from the probabilistic consequences in §§2–4.
The 'next' field allows the paper's padding by a top chain. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

noncomputable def widthMean (u : P) := meanRank u - M u

structure Early (x y z : P) (idx : P → ℕ) : Prop where
  inj : Function.Injective idx
  start : idx x = 1 ∧ idx y = 2 ∧ idx z = 3
  pos : ∀ i, 1 ≤ idx i
  prev : ∀ i, 1 < idx i → ∃ j, idx j + 1 = idx i
  next : ∀ u : Rem x y z, special x y z u → ∃ j, idx j = idx u.val + 1
  order : ∀ i j, i < j → idx i < idx j
  inv : ∀ i j, idx i < idx j → prob P j i ≤ 1/3
  disp : ∀ i, (idx i:ℚ)-Rank.D ≤ meanRank i ∧ meanRank i ≤ (idx i:ℚ)+Rank.D
  span : ∀ i j, idx i ≤ idx j →
    meanRank i + Rank.L (idx j-idx i:ℕ) ≤ meanRank j
  gap : ∀ i j, idx i+1 = idx j →
    meanRank i + Rank.a + Rank.b * max (widthMean i) (widthMean j) ≤ meanRank j
  shift : ∀ i j, idx i+1 = idx j → (∃ w, w < j) → ¬ i < j → ¬ j < i → B i j ≤ 1/3 →
    meanRank i + 1/3 + Rank.C (B i j)*(meanRank i - M j + B i j) ≤ meanRank j

variable {idx : P → ℕ}

lemma Early.eq_start (a : Early x y z idx) (o : Opening x y z) : EqualStarts x y z :=
  o.equal_starts (a.inv _ _ (by rw [a.start.1,a.start.2.1]; decide))
    (a.inv _ _ (by rw [a.start.2.1,a.start.2.2]; decide))

lemma Early.rem_idx (a : Early x y z idx) (u : Rem x y z) : 4 ≤ idx u.val := by
  obtain ⟨ox,oy,oz⟩ := u.property
  obtain ⟨i,j,k⟩ := a.start
  have p := a.pos u.val
  have q := a.inj.ne ox
  have r := a.inj.ne oy
  have s := a.inj.ne oz
  omega

lemma Early.into_rem (a : Early x y z idx) {u : P} (h : 4 ≤ idx u) : rest x y z u := by
  obtain ⟨i,j,k⟩ := a.start
  exact ⟨fun e => by rw [e,i] at h; omega,fun e => by rw [e,j] at h; omega,
    fun e => by rw [e,k] at h; omega⟩

lemma Early.adjacent (a : Early x y z idx) {i j : P} (eq : idx i+1 = idx j) :
    meanRank i + Rank.a + Rank.b * widthMean i ≤ meanRank j ∧
    meanRank i + Rank.a + Rank.b * widthMean j ≤ meanRank j := by
  have p : 0 ≤ Rank.b := by unfold Rank.b; norm_num
  have h := a.gap i j eq
  exact ⟨(add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) p)).trans h,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) p)).trans h⟩

lemma Early.next_cap (a : Early x y z idx) {u : Rem x y z} (h : special x y z u) :
    meanRank u.val + Rank.a + Rank.b * widthMean u.val ≤ (idx u.val:ℚ) + 1 + Rank.D := by
  obtain ⟨v,hv⟩ := a.next u h
  have q := (a.adjacent hv.symm).1.trans (a.disp v).2
  rw [hv,Nat.cast_add,Nat.cast_one] at q
  exact q

lemma Early.limits (a : Early x y z idx) (o : Opening x y z)
    {u : Rem x y z} (h : special x y z u) : widthMean u.val < 24 ∧ idx u.val ≤ 29 := by
  have e := a.eq_start o
  have b := a.rem_idx u
  obtain ⟨w,hw⟩ := a.prev u.val (by omega)
  have he : (idx w:ℚ)+1 = idx u.val := by exact_mod_cast hw
  have ub := special_M o e h
  unfold Rank.meanBound at ub
  refine Rank.label_bound (M:=M u.val) ?_ ?_ ?_
  · linarith only [he,(a.disp w).1,(a.adjacent hw).2,a.next_cap h]
  · linarith only [ub,t_le_one o e]
  · unfold widthMean
    linarith only [(a.disp u.val).1]

lemma Early.mass_floor (a : Early x y z idx) (o : Opening x y z)
    {u : Rem x y z} (h : special x y z u) :
    (2-t x y z)/3 ≤ lead u * ((idx u.val:ℚ)-1+Rank.D) := by
  obtain ⟨v,hv⟩ := a.next u h
  have q := a.rem_idx u
  let w : Rem x y z := ⟨v,a.into_rem (by omega)⟩
  have ne : u.val ≠ v := fun eq => by rw [eq] at hv; omega
  have l := a.inv u.val v (by omega)
  have g : 2/3 ≤ prob P u.val v := by linarith only [l,prob_sum ne]
  have mu : minimal u := h.elim And.left And.left
  apply (next_bound o (a.eq_start o) (u:=u) (v:=w)
    (fun eq => ne (congrArg Subtype.val eq)) mu g).trans
  apply mul_le_mul_of_nonneg_left _ (lead_nn u)
  change meanRank v-2 ≤ _
  have p := (a.disp v).2
  rw [hv,Nat.cast_add,Nat.cast_one] at p
  linarith only [p]

end Aigner.Runs
