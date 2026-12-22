module

public import ApplyInduct
public import ApplyEarly

@[expose] public section

/-! Lifting the one-child split to the conditional classification of Theorem 2.
The early-prefix estimates are explicitly assumed after padding. The
padding may add points above all old ones. Only this fact is needed
to pull the triple back to the original order. -/
namespace Aigner.Runs
open Factor

def EarlyInputs : Prop :=
  ∀ (T : Type) [Fintype T] [PartialOrder T], Nonempty T → AtMost T (1/3) →
    (¬ ∃ x : T, ∀ v, x ≤ v) →
    ∃ (Q : Type) (_ : Fintype Q) (_ : PartialOrder Q) (f : T → Q),
      Function.Injective f ∧ (∀ u v, f u < f v ↔ u < v) ∧
      (∀ w, (¬ ∃ v, f v = w) → ∀ u, f u < w) ∧
      ∃ (x y z : Q) (idx : Q → ℕ), Opening x y z ∧ Early x y z idx ∧ ∃ v, 10 ≤ idx v

def OneChild : Prop :=
  ∀ (Q : Type) [Fintype Q] [PartialOrder Q] (x y z : Q) (idx : Q → ℕ),
    Early x y z idx → Opening x y z → AtMost Q (1/3) → (∃ v, 10 ≤ idx v) →
    ∀ v, rest x y z v → x < v ∧ y < v ∧ z < v

lemma Early.atMost {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
    {idx : P → ℕ} (a : Early x y z idx) : AtMost P (1/3) := by
  intro u v ne
  rcases lt_or_gt_of_ne (a.inj.ne ne) with h|h
  · exact (min_le_right _ _).trans (a.inv u v h)
  · exact (min_le_left _ _).trans (a.inv v u h)

theorem local_of_padded (inputs : EarlyInputs) (one : OneChild) : LocalSplit := by
  intro T _ _ ne bound no
  obtain ⟨Q,fi,po,f,inj,ord,high,x,y,z,idx,o,a,pad⟩ := inputs T ne bound no
  obtain ⟨u⟩ := ne
  obtain ⟨i,rfl⟩ : ∃ v, f v = x := by
    by_contra h
    exact o.min₁ (f u) (high x h u)
  obtain ⟨j,rfl⟩ : ∃ v, f v = y := by
    by_contra h
    exact o.min₂ (f u) (high y h u)
  have noyz : ¬ f j < z := fun lt => o.xy (zpred o (a.eq_start o) (f j) lt).symm
  obtain ⟨k,rfl⟩ : ∃ v, f v = z := by
    by_contra h
    exact noyz (high z h j)
  refine ⟨i,j,k,fun e => o.xy (congrArg f e),fun e => o.xz.ne (congrArg f e),
    fun e => o.yz (congrArg f e),.inr ⟨i,j,k,rfl,(ord i k).mp o.xz,
      fun h => o.min₂ _ ((ord i j).mpr h),fun h => o.min₁ _ ((ord j i).mpr h),
      fun h => noyz ((ord j k).mpr h),fun h => o.min₂ _ ((ord k j).mpr h)⟩,?_⟩
  intro v vi vj vk
  obtain ⟨xv,yv,zv⟩ := one Q _ _ _ idx a o a.atMost pad (f v)
    ⟨inj.ne vi,inj.ne vj,inj.ne vk⟩
  exact ⟨(ord _ _).mp xv,(ord _ _).mp yv,(ord _ _).mp zv⟩

theorem global_classification (inputs : EarlyInputs) (one : OneChild)
    (P : Type) [Fintype P] [PartialOrder P] (nc : ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x) :
    (AtMost P (1/3) ↔ HasBalance P (1/3)) ∧ (HasBalance P (1/3) ↔ Decomposes P) ∧
    (HasBalance P (1/3) → width P = 2) :=
  Factor.classify (local_of_padded inputs one) nc

end Aigner.Runs
