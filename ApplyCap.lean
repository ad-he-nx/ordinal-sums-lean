module

public import ApplyPred
public import PreprintProofs.Aigner.Support

@[expose] public section

/-! Section 5, backward cap propagation. The proof uses an injective
one-place shift. When the left and right distances are d and e,
respectively, d(e+1) becomes (d'+1)e' after shifting. The common
quadratic term then cancels on summing over all extensions. -/
namespace Aigner.Runs
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {u v : P}

def leftSpace (u : P) (f : Ranks P) := (f u).val-predLast u f
def rightSpace (u v : P) (f : Ranks P) := (f v).val-(f u).val-1
def predecessor (u : P) (f : Ranks P) : P :=
  f.symm ⟨(f u).val-1,lt_of_le_of_lt (Nat.sub_le _ _) (f u).isLt⟩
def backward (u : P) (f : Ranks P) := exchange (predecessor u f) u f

lemma pred_le {f : Ranks P} (mono : StrictMono f) (u : P) :
    predLast u f ≤ (f u).val := by
  apply Finset.sup_le
  intro i hi
  exact Fin.lt_def.mp (mono (mem_filter.mp hi).2)

lemma back_step {f : Ranks P} (p : 0 < leftSpace u f) :
    (f (predecessor u f)).val+1 = (f u).val := by
  simp only [predecessor,Equiv.apply_symm_apply]
  unfold leftSpace at p
  omega

lemma back_free {f : Ranks P} (p : 0 < leftSpace u f) : ¬ predecessor u f < u := by
  intro lt
  have le : rank (predecessor u f) f ≤ predLast u f :=
    le_sup (f:=fun a => rank a f) (mem_filter.mpr ⟨mem_univ _,lt⟩)
  rw [rank,back_step p] at le
  exact p.ne' (Nat.sub_eq_zero_of_le le)

lemma back_ok {f : Ranks P} (m : f ∈ extensions P) (p : 0 < leftSpace u f) :
    backward u f ∈ extensions P :=
  mem_extensions.mpr (Tails.adjacent (mem_extensions.mp m) (back_step p) (back_free p))

lemma back_inj {f g : Ranks P} (p : 0 < leftSpace u f) (q : 0 < leftSpace u g)
    (e : backward u f = backward u g) : f = g := by
  have eq : f (predecessor u f) = g (predecessor u g) := by
    simpa [backward,exchange] using DFunLike.congr_fun e u
  have l : f u = g u := by
    apply Fin.ext
    rw [← back_step p,← back_step q,eq]
  have z : predecessor u f = predecessor u g := by
    apply (backward u g).injective
    calc
      _ = backward u f (predecessor u f) := by rw [e]
      _ = _ := by simp [backward,exchange,l]
  unfold backward at e
  rw [z] at e
  exact exchange_injective _ _ e

lemma pred_unchanged {f : Ranks P} (p : 0 < leftSpace u f) :
    predLast u (backward u f) = predLast u f := by
  unfold predLast
  apply sup_congr rfl
  intro i hi
  have lt := (mem_filter.mp hi).2
  have ne : i ≠ predecessor u f := fun eq => back_free p (eq ▸ lt)
  simp [rank,backward,exchange,Equiv.swap_apply_of_ne_of_ne ne lt.ne]

lemma back_phi {f : Ranks P} (lt : u < v) (m : f ∈ extensions P) (p : 0 < leftSpace u f) :
    (leftSpace u (backward u f)+1) * rightSpace u v (backward u f) =
      leftSpace u f * (rightSpace u v f+1) := by
  have low := Fin.lt_def.mp (mem_extensions.mp m lt)
  have st := back_step p
  have ne : v ≠ predecessor u f := by intro h; rw [h] at low; omega
  have mv : backward u f v = f v := by
    simp [backward,exchange,Equiv.swap_apply_of_ne_of_ne ne lt.ne.symm]
  have mu : backward u f u = f (predecessor u f) := by simp [backward,exchange]
  unfold leftSpace rightSpace
  rw [pred_unchanged p,mv,mu]
  unfold leftSpace at p
  congr 1 <;> omega

lemma space_sum (lt : u < v) :
    ∑ f ∈ extensions P, leftSpace u f ≤ ∑ f ∈ extensions P, rightSpace u v f := by
  let D := (extensions P).filter (fun f => 0 < leftSpace u f)
  let A (f : Ranks P) := leftSpace u f * (rightSpace u v f+1)
  let C (f : Ranks P) := (leftSpace u f+1)*rightSpace u v f
  have sub : D.image (backward u) ⊆ extensions P := by
    intro g hg
    obtain ⟨f,m,rfl⟩ := mem_image.mp hg
    exact back_ok (mem_filter.mp m).1 (mem_filter.mp m).2
  have inj : Set.InjOn (backward u) D :=
    fun _ m _ n => back_inj (mem_filter.mp m).2 (mem_filter.mp n).2
  have le : ∑ f ∈ extensions P, A f ≤ ∑ f ∈ extensions P, C f := by
    calc
      _ = ∑ f ∈ D, A f := by
        symm
        apply sum_subset (filter_subset _ _)
        intro f m no
        have z : leftSpace u f = 0 := Nat.eq_zero_of_not_pos
          (fun p => no (mem_filter.mpr ⟨m,p⟩))
        simp [A,z]
      _ = ∑ g ∈ D.image (backward u), C g := by
        rw [sum_image inj]
        exact sum_congr rfl (fun f m => (back_phi lt (mem_filter.mp m).1 (mem_filter.mp m).2).symm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  simp only [A,C,mul_add,add_mul,mul_one,one_mul,sum_add_distrib] at le
  exact Nat.le_of_add_le_add_left le

theorem insertion_cap (lt : u < v) : 2*meanRank u ≤ meanRank v + M u := by
  have h (f) (m : f ∈ extensions P) :
      2*rank u f + rightSpace u v f = rank v f + predLast u f + leftSpace u f := by
    have q := Fin.lt_def.mp (mem_extensions.mp m lt)
    have l := pred_le (mem_extensions.mp m) u
    unfold rank rightSpace leftSpace
    omega
  have eq := sum_congr (s₁:=extensions P) rfl h
  simp only [sum_add_distrib,← mul_sum] at eq
  have l := space_sum lt
  have cap : 2*mass u ≤ mass v + ∑ f ∈ extensions P, predLast u f := by
    unfold mass; omega
  unfold meanRank M
  rw [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast cap

end
end Aigner.Runs
