module

public import Independent.Padding
public import Independent.Reduction

@[expose] public section

/-!
The remaining early estimates are stated only for posets with a largest
point and at least ten elements. The labels are determined by pairwise
comparisons. Their existence, consecutiveness and order compatibility
follow from the weak balance bound. Padding preserves that bound.
-/
namespace Aigner.Runs
open Majority
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P]

structure Numerical (P : Type) [Fintype P] [PartialOrder P] : Prop where
  disp : ∀ i : P, (Majority.index i:ℚ)-Rank.D ≤ meanRank i ∧ meanRank i ≤ (Majority.index i:ℚ)+Rank.D
  span : ∀ i j : P, Majority.index i ≤ Majority.index j →
    meanRank i + Rank.L (Majority.index j-Majority.index i:ℕ) ≤ meanRank j
  gap : ∀ i j : P, Majority.index i+1 = Majority.index j →
    meanRank i + Rank.a + Rank.b * max (widthMean i) (widthMean j) ≤ meanRank j
  shift : ∀ i j : P, Majority.index i+1 = Majority.index j → (∃ w, w < j) → ¬ i < j → ¬ j < i → B i j ≤ 1/3 →
    meanRank i + 1/3 + Rank.C (B i j)*(meanRank i - M j + B i j) ≤ meanRank j

structure Estimates (P : Type) [Fintype P] [PartialOrder P] : Prop extends Numerical P where
  opening : ∃ x y z : P, index x = 1 ∧ index y = 2 ∧ index z = 3 ∧
    (∀ v, ¬ v < y) ∧ x < z ∧
    ∀ v, v ≠ x → v ≠ y → v ≠ z → ∃ w, w ≠ x ∧ w < v

def EstimateInput : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P], AtMost P (1/3) →
    (¬ ∃ x : P, ∀ v, x ≤ v) → 10 ≤ Fintype.card P → (∃ t : P, ∀ u, u ≤ t) → Estimates P

lemma every_index (b : AtMost P (1/3)) {i : ℕ} (p : 1 ≤ i) (le : i ≤ Fintype.card P) :
    ∃ v : P, index v = i := by
  obtain ⟨v,hv⟩ := (ranking b).surjective ⟨i-1,by omega⟩
  exact ⟨v,by rw [← label b v,hv]; dsimp; omega⟩

lemma initial_estimates (b : AtMost P (1/3)) (len : 10 ≤ Fintype.card P)
    (top : ∃ t : P, ∀ u, u ≤ t) (h : Estimates P) :
    ∃ x y z : P, Opening x y z ∧ Early x y z index ∧ ∃ v : P, 10 ≤ index v := by
  obtain ⟨x,y,z,ix,iy,iz,my,xz,other⟩ := h.opening
  have mono : StrictMono (index (P:=P)) := fun _ _ lt => less b (order_wins lt)
  have mx (v : P) (lt : v < x) : False := by
    have := mono lt
    rw [ix] at this
    exact (Nat.not_lt_of_ge (Nat.succ_pos _ : 0 < index v)) this
  have o : Opening x y z := ⟨fun e => by rw [e,iy] at ix; contradiction,
    xz,fun e => by rw [e,iz] at iy; contradiction,mx,my,other⟩
  obtain ⟨v,m⟩ := every_index b (by decide : 1 ≤ 10) len
  refine ⟨x,y,z,o,⟨distinct b,⟨ix,iy,iz⟩,fun _ => Nat.succ_pos _,?_,?_,
    fun _ _ => @mono _ _,fun _ _ => inversion b,h.disp,h.span,h.gap,h.shift⟩,
    v,le_of_eq m.symm⟩
  · intro u hu
    obtain ⟨w,hw⟩ := every_index b (show 1 ≤ index u-1 by omega) (by have := bounded u; omega)
    exact ⟨w,by omega⟩
  · intro u spec
    obtain ⟨t,mt⟩ := top
    have different : u.val ≠ t := by
      intro eq
      have zt := lt_of_le_of_ne (mt z) (fun e => u.property.2.2 (eq.trans e.symm))
      have yt := lt_of_le_of_ne (mt y) (fun e => u.property.2.1 (eq.trans e.symm))
      rw [← eq] at zt yt
      exact spec.elim (fun h => h.2 zt) (fun h => h.2 yt)
    have lt := mono (lt_of_le_of_ne (mt u.val) different)
    exact every_index b (Nat.succ_pos _) (lt.trans_le (bounded t))

theorem early_of_estimates (h : EstimateInput) : EarlyInputs := by
  intro T _ _ ne bound no
  obtain ⟨Q,fi,po,f,inj,ord,high,b,nq,len,top⟩ := Padding.pad 10 ne bound no
  obtain ⟨x,y,z,o,a,v,pad⟩ := initial_estimates b len top (h Q b nq len top)
  exact ⟨Q,fi,po,f,inj,ord,high,x,y,z,index,o,a,v,pad⟩

/-- The reduction for the original insertion argument. -/
theorem classification_from_estimates (early : EstimateInput)
    (lc : ∀ (Q : Type) [Fintype Q] [PartialOrder Q], Tails.RankLC Q)
    (checks : Scores.RowTests)
    (P : Type) [Fintype P] [PartialOrder P] (nc : ∃ u v : P, ¬ u ≤ v ∧ ¬ v ≤ u) :
    (AtMost P (1/3) ↔ HasBalance P (1/3)) ∧ (HasBalance P (1/3) ↔ Decomposes P) ∧
    (HasBalance P (1/3) → width P = 2) :=
  Scores.insertion_reduction (early_of_estimates early) lc checks P nc

end Aigner.Runs
