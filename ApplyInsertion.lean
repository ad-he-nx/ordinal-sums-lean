module

public import ApplyStrict

@[expose] public section

/-! First place versus expected rank, §3. The quadratic lower bound is
the insertion estimate. We prove it by conditioning, using the fact
that a minimal point can be swapped with any other first choice. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical
noncomputable section
variable {r : Rel} {S : Points} {x i : ℕ}

def atPoint (x i : ℕ) := i == x
def height (r : Rel) (S : Points) (x : ℕ) := reach r (atPoint x) S

lemma height_rec (s : OrderWords.Strict r) (m : x ∈ S) :
    height r S x =
      1+∑ i ∈ S.erase x, first r S i * height r (S.erase i) x := by
  unfold height
  rw [hit_go s,← add_sum_erase _ _ m,show go r (atPoint x) S x = 0 by simp [go,atPoint],
      zero_mul,zero_add]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [go,atPoint,(mem_erase.mp hi).1]

lemma first_positive (s : OrderWords.Strict r) (f : Free r S x) :
    0 < first r S x := by
  rw [first_eq f]
  exact div_pos (mass_pos s _) (mass_pos s _)

lemma first_other (s : OrderWords.Strict r) (m : x ∈ S) :
    ∑ i ∈ S.erase x, first r S i = 1-first r S x := by
  rw [sum_erase_eq_sub m,dist s ⟨x,m⟩]

lemma first_swap (s : OrderWords.Strict r) (f : Free r S x) (_hi : i ∈ S) :
    first r S i * first r (S.erase i) x ≤ first r S x * first r (S.erase x) i := by
  by_cases u : Free r S i
  · rw [first_eq u,first_eq f,first_eq (f.erase i),first_eq (u.erase x),erase_right_comm]
    have a := (mass_pos s (S.erase i)).ne'
    have b := (mass_pos s (S.erase x)).ne'
    have l := (mass_pos s S).ne'
    field_simp
    exact le_rfl
  · rw [first_zero u,zero_mul]
    exact mul_nonneg (first_nn s _ _) (first_nn s _ _)

lemma first_second (s : OrderWords.Strict r) (f : Free r S x) :
    (∑ i ∈ S.erase x, first r S i * first r (S.erase i) x) ≤ first r S x := by
  rcases (S.erase x).eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; exact first_nn s _ _
  calc
    _ ≤ ∑ i ∈ S.erase x, first r S x * first r (S.erase x) i :=
      sum_le_sum (fun _ hi => first_swap s f (mem_erase.mp hi).2)
    _ = _ := by rw [← mul_sum,dist s h,mul_one]

private lemma tangent {u H : ℚ} (hu : 0 < u) (ih : 1+1/u ≤ 2*H) (L : ℚ) :
    (1+2*L)-L^2*u ≤ 2*H := by
  apply le_trans _ ih
  have q : 2*L-L^2*u ≤ 1/u := by
    rw [le_div_iff₀ hu]
    nlinarith only [sq_nonneg (1-L*u)]
  linarith only [q]

theorem insertion (s : OrderWords.Strict r) (m : x ∈ S) (f : Free r S x) :
    1+1/first r S x ≤ 2*height r S x := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let L := (1-first r S x) / first r S x
    have est (i) (hi : i ∈ S.erase x) :
        first r S i * (1+2*L) - L^2*(first r S i*first r (S.erase i) x)
        ≤ 2*(first r S i * height r (S.erase i) x) := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have l := ih _ (erase_ssubset mem) (mem_erase.mpr ⟨ne.symm,m⟩) (f.erase i)
      have t := tangent (first_positive s (f.erase i)) l L
      linarith only [mul_le_mul_of_nonneg_left t (first_nn s S i)]
    have b := sum_le_sum est
    rw [sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,first_other s m] at b
    have a := mul_le_mul_of_nonneg_left (first_second s f) (sq_nonneg L)
    have E : 2+(1-first r S x)*(1+2*L)-L^2*first r S x = 1+1/first r S x := by
      have q := (first_positive s f).ne'
      dsimp [L]
      field_simp
      ring
    rw [height_rec s m]
    linarith only [a,b,E]

end
end Aigner.Deletion
