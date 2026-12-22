module

public import ApplyInsertion
public import PreprintProofs.Aigner.Common

@[expose] public section

/-! The two stopping estimates for the relative order of two minima
in §3. Every probability is taken in the actual uniform extension law.
All ranks in the recurrence are one-based. -/
namespace Aigner.Deletion
open Finset OrderWords
open scoped Classical
noncomputable section
variable {r : Rel} {S : Points} {x y i : ℕ}

def towards (x y : ℕ) (w : Seq) : ℚ := if w.idxOf x < w.idxOf y then 1 else 0
def win (r : Rel) (S : Points) (x y : ℕ) := score r S (towards x y)
def eitherPoint (x y i : ℕ) := atPoint x i || atPoint y i
def waitFor (r : Rel) (S : Points) (x y : ℕ) := reach r (eitherPoint x y) S
def outside (S : Points) (x y : ℕ) := (S.erase y).erase x

lemma win_nn (s : OrderWords.Strict r) (S : Points) (x y : ℕ) : 0 ≤ win r S x y := by
  apply score_nn s
  intro w _
  unfold towards
  split <;> norm_num

lemma condition (s : OrderWords.Strict r) (ne : S.Nonempty) (f : Seq → ℚ) :
    score r S f = ∑ i ∈ S, first r S i * score r (S.erase i) (fun w => f (i::w)) := by
  exact partition s ne f

lemma height_two (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S) (d : x ≠ y) :
    height r S y = 1+first r S x * height r (S.erase x) y +
      ∑ i ∈ outside S x y, first r S i * height r (S.erase i) y := by
  rw [height_rec s b,← add_sum_erase _ _ (mem_erase.mpr ⟨d,a⟩ : x ∈ S.erase y),← add_assoc]
  rfl

lemma wait_rec (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S) (d : x ≠ y) :
    waitFor r S x y = 1+∑ i ∈ outside S x y, first r S i * waitFor r (S.erase i) x y := by
  unfold waitFor outside
  rw [hit_go s,← add_sum_erase _ _ b,← add_sum_erase _ _ (mem_erase.mpr ⟨d,a⟩ : x ∈ S.erase y),
    show go r (eitherPoint x y) S y = 0 by simp [go,eitherPoint,atPoint],
    show go r (eitherPoint x y) S x = 0 by simp [go,eitherPoint,atPoint],
    zero_mul,zero_mul,zero_add,zero_add]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨nx,hy⟩ := mem_erase.mp hi
  simp [go,eitherPoint,atPoint,nx,(mem_erase.mp hy).1]

lemma win_rec (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S) (d : x ≠ y) :
    win r S x y = first r S x +
      ∑ i ∈ outside S x y, first r S i * win r (S.erase i) x y := by
  have one : score r (S.erase x) (fun w => towards x y (x::w)) = 1 := by
    have h := (mass_pos s (S.erase x)).ne'
    simpa [score,towards,d,mass] using (show mass r (S.erase x) / mass r (S.erase x) = 1 from div_self h)
  have zero : score r (S.erase y) (fun w => towards x y (y::w)) = 0 := by
    simp [score,towards,List.idxOf_cons]
  unfold win outside
  rw [condition s ⟨x,a⟩,← add_sum_erase _ _ b,
    ← add_sum_erase _ _ (mem_erase.mpr ⟨d,a⟩ : x ∈ S.erase y),
    zero,mul_zero,zero_add,one,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨nx,hy⟩ := mem_erase.mp hi
  have ny := (mem_erase.mp hy).1
  have eq : (fun w => towards x y (i::w)) = towards x y := by
    funext w
    simp [towards,nx,ny]
  rw [eq]

lemma outside_spec (h : i ∈ outside S x y) : i ≠ x ∧ i ≠ y ∧ i ∈ S :=
  ⟨(mem_erase.mp h).1,mem_erase.mp (mem_erase.mp h).2⟩

theorem win_lower (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S) (d : x ≠ y) :
    first r S x * waitFor r S x y ≤ win r S x y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [win_rec s a b d,wait_rec s a b d,mul_add,mul_one,mul_sum]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i hi
    obtain ⟨nx,ny,m⟩ := outside_spec hi
    by_cases f : Free r S i
    · have h := ih _ (erase_ssubset m) (mem_erase.mpr ⟨nx.symm,a⟩)
        (mem_erase.mpr ⟨ny.symm,b⟩)
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (first_nn s _ _)
      exact le_trans (mul_le_mul_of_nonneg_right (first_increases s m f a nx.symm)
        (reach_nn s _ _)) h
    · rw [first_zero f,zero_mul,mul_zero,zero_mul]

theorem win_delay (s : OrderWords.Strict r) (a : x ∈ S) (b : y ∈ S) (d : x ≠ y) :
    height r S y ≤ waitFor r S x y + win r S x y * height r S y := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have down (i : ℕ) (m : i ∈ S) (n : i ≠ y) :
        first r S i * height r (S.erase i) y ≤ first r S i * height r S y := by
      by_cases f : Free r S i
      · exact mul_le_mul_of_nonneg_left
          (deletes s (selected.mpr ⟨m,f⟩) (by simp [atPoint,n] : atPoint y i = false))
          (first_nn s _ _)
      · rw [first_zero f,zero_mul,zero_mul]
    have bound (i) (hi : i ∈ outside S x y) :
        first r S i * height r (S.erase i) y ≤
        first r S i * waitFor r (S.erase i) x y +
        first r S i * win r (S.erase i) x y * height r S y := by
      obtain ⟨nx,ny,m⟩ := outside_spec hi
      have h := ih _ (erase_ssubset m) (mem_erase.mpr ⟨nx.symm,a⟩)
        (mem_erase.mpr ⟨ny.symm,b⟩)
      have t := mul_le_mul_of_nonneg_left h (first_nn s S i)
      have z := mul_le_mul_of_nonneg_left (down i m ny) (win_nn s (S.erase i) x y)
      linarith only [t,z]
    have e := sum_le_sum bound
    rw [sum_add_distrib,← sum_mul] at e
    rw [win_rec s a b d,wait_rec s a b d]
    linarith only [height_two s a b d,down x a d,e]

end
end Aigner.Deletion
