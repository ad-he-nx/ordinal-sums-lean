module

public import Neighbor.Tails
public import Neighbor.Scalar

@[expose] public section

/-! From the two rank tails to a lower bound on the mean. -/
namespace Neighbor
open Finset
open scoped Classical
noncomputable section

variable {Ω : Type*} {S : Finset Ω} {X : Ω → ℤ}

def count (S : Finset Ω) (X : Ω → ℤ) (i : ℤ) : ℝ := (upto S X i).card
def shortfall (S : Finset Ω) (X : Ω → ℤ) (i : ℤ) : ℝ :=
  ∑ w ∈ S, (max (i-X w) 0 : ℤ)
def avg (S : Finset Ω) (X : Ω → ℤ) : ℝ := (∑ w ∈ S, (X w : ℝ)) / S.card

theorem count_ge (S : Finset Ω) (X : Ω → ℤ) (i : ℤ) : 0 ≤ count S X i :=
  Nat.cast_nonneg _

theorem inc (S : Finset Ω) (X : Ω → ℤ) (i : ℤ) :
    count S X (i+1) = count S X i + (atLevel S X (i+1)).card := by
  have eq : upto S X (i+1) = upto S X i ∪ atLevel S X (i+1) := by
    ext x
    simp only [upto,atLevel,mem_union,mem_filter]
    grind
  have d : Disjoint (upto S X i) (atLevel S X (i+1)) := by
    apply disjoint_left.mpr
    intro w h g
    have := (mem_filter.mp h).2
    have := (mem_filter.mp g).2
    omega
  unfold count
  rw [eq,card_union_of_disjoint d,Nat.cast_add]

theorem logc (h : ConcaveCounts S X) (i : ℤ) :
    count S X (i-1) * count S X (i+1) ≤ count S X i ^ 2 := by
  have v : count S X (i-1) * (atLevel S X (i+1)).card ≤
      (atLevel S X i).card * count S X i := by
    unfold count
    exact_mod_cast h i
  have w := inc S X (i-1)
  rw [sub_add_cancel] at w
  rw [inc]
  linarith only [v,congrArg (fun z => z * count S X i) w]

theorem delta_cost (S : Finset Ω) (X : Ω → ℤ) (i : ℤ) :
    shortfall S X (i+1) = shortfall S X i + count S X i := by
  unfold shortfall count upto
  rw [←sum_boole,←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  split
  · rw [max_eq_left (by omega : 0 ≤ i+1-X w),max_eq_left (by omega : 0 ≤ i-X w)]
    push_cast;ring
  · rw [max_eq_right (by omega : i+1-X w ≤ 0),max_eq_right (by omega : i-X w ≤ 0)]
    simp

theorem cost_zero {i : ℤ} (h : ∀ w ∈ S, i ≤ X w) : shortfall S X i = 0 := by
  apply sum_eq_zero
  intro w hw
  rw [max_eq_right (sub_nonpos.mpr (h w hw)),Int.cast_zero]

theorem backward (h : ConcaveCounts S X) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (i : ℤ) (lo : ∀ w ∈ S, i ≤ X w + n)
    (base : (t+1)*count S X i ≤ t*count S X (i+1)) :
    shortfall S X i ≤ t*count S X i := by
  induction n generalizing i with
  | zero =>
    rw [cost_zero (by simpa using lo)]
    exact mul_nonneg ht.le (count_ge _ _ _)
  | succ n ih =>
    by_cases q : count S X i = 0
    · have nil : ∀ w ∈ S, i ≤ X w := by
        intro w hw
        by_contra! e
        have u : 0 < (upto S X i).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,e.le⟩⟩
        unfold count at q
        exact (Nat.cast_pos.mpr u : (0:ℝ) < _).ne' q
      rw [cost_zero nil,q,mul_zero]
    have pos := lt_of_le_of_ne (count_ge S X i) (Ne.symm q)
    have v : (t+1)*count S X (i-1) ≤ t * count S X i := by
      apply le_of_mul_le_mul_right _ pos
      linarith only [mul_le_mul_of_nonneg_right base (count_ge S X (i-1)),
        mul_le_mul_of_nonneg_left (logc h i) ht.le]
    have s := ih (i-1) (by intro w hw;have := lo w hw;omega) (by rwa [sub_add_cancel])
    have c := delta_cost S X (i-1)
    rw [sub_add_cancel] at c
    linarith only [s,c,v]

theorem forward (h : ConcaveCounts S X) (pos : 0 < count S X 0) {r : ℝ}
    (base : count S X 1 = r * count S X 0) (k : ℕ) :
    count S X (k+1) ≤ r * count S X k := by
  induction k with
  | zero => simpa only [Nat.cast_zero,zero_add] using base.le
  | succ k ih =>
    have u : count S X 0 ≤ count S X k := by
      unfold count
      apply Nat.cast_le.mpr
      apply card_le_card
      intro a ha
      obtain ⟨mem,le⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem,by omega⟩
    push_cast
    apply le_of_mul_le_mul_left _ (pos.trans_le u)
    have t := logc h (k+1)
    rw [add_sub_cancel_right] at t
    linarith only [t,mul_le_mul_of_nonneg_left ih (count_ge S X (k+1))]

theorem step_bound (h : ConcaveCounts S X) (pos : 0 < count S X 0) {r : ℝ} (hr : 0 ≤ r)
    (base : count S X 1 = r * count S X 0) (k : ℕ) :
    count S X k ≤ count S X 0 * r^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    apply (forward h pos base k).trans
    linarith only [mul_le_mul_of_nonneg_left ih hr]

theorem first_pos (h : ConcaveCounts S X) (pos : 0 < count S X 0)
    (less : count S X 0 < S.card) (ne : S.Nonempty) :
    0 < ((atLevel S X 1).card : ℝ) := by
  by_contra! n
  have b := inc S X 0
  rw [zero_add] at b
  have base : count S X 1 = 1 * count S X 0 := by
    have v : (0:ℝ) ≤ (atLevel S X 1).card := Nat.cast_nonneg _
    linarith
  obtain ⟨w,_,v⟩ := exists_max_image S X ne
  have u := step_bound h pos zero_le_one base (X w).toNat
  have e : upto S X (X w).toNat = S :=
    filter_true_of_mem (by intro a ha;have := v a ha;omega)
  simp only [count,e,one_pow,mul_one] at u
  exact less.not_ge u

theorem floor_avg (S : Finset Ω) (X : Ω → ℤ) (ne : S.Nonempty) (i : ℤ) :
    (i:ℝ) - shortfall S X i / S.card ≤ avg S X := by
  have pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have e : (∑ _w ∈ S, (i:ℝ)) - ∑ w ∈ S, ((max (i-X w) 0 : ℤ) : ℝ) ≤ ∑ w ∈ S, (X w : ℝ) := by
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro w _
    have := le_max_left (i-X w) 0
    exact_mod_cast (show i - max (i-X w) 0 ≤ X w by omega)
  rw [sum_const,nsmul_eq_mul] at e
  unfold avg shortfall
  field_simp
  linarith

theorem estimate (h : ConcaveCounts S X) (pos : 0 < count S X 0) (ne : S.Nonempty)
    {t : ℝ} (ht : 0 < t) (e : count S X 0 = t*(atLevel S X 1).card) (k : ℕ) :
    shortfall S X k ≤ count S X 0 * t * (1 + 1/t)^k := by
  have base : count S X 1 = (1 + 1/t) * count S X 0 := by
    have q := inc S X 0
    rw [zero_add] at q
    field_simp
    linarith only [e,congrArg (fun z => z*t) q]
  induction k with
  | zero =>
    rw [Nat.cast_zero,pow_zero,mul_one,mul_comm]
    obtain ⟨w,_,v⟩ := exists_min_image S X ne
    apply backward h ht (-X w).toNat _ (by intro a ha;have := v a ha;omega)
    rw [zero_add,base]
    field_simp
    exact le_rfl
  | succ k ih =>
    rw [Nat.cast_succ,delta_cost,pow_succ]
    have u := step_bound h pos (by positivity) base k
    apply (add_le_add ih u).trans
    field_simp
    exact le_of_eq (by ring)

theorem mean_bounds (h : ConcaveCounts S X) (ne : S.Nonempty)
    (q : count S X 0 / S.card ≤ 7/20) :
    23/50 ≤ avg S X ∧ ((atLevel S X 1).card / (S.card:ℝ) ≤ 1/2 → 11/20 ≤ avg S X) := by
  have d : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  rcases (count_ge S X 0).eq_or_lt with z|p
  · have u : ∀ w ∈ S, 1 ≤ X w := by
      intro w hw
      by_contra! e
      have v : 0 < (upto S X 0).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,by omega⟩⟩
      exact (Nat.cast_pos.mpr v : (0:ℝ) < _).ne z
    have f := floor_avg S X ne 1
    rw [cost_zero u,Int.cast_one,zero_div,sub_zero] at f
    exact ⟨by linarith,fun _ => by linarith⟩
  have b := first_pos h p (by rw [div_le_iff₀ d] at q;linarith) ne
  let t := count S X 0 / ((atLevel S X 1).card:ℝ)
  have ht : 0 < t := div_pos p b
  have e : count S X 0 = t * (atLevel S X 1).card := (div_mul_cancel₀ _ b.ne').symm
  apply numerical (div_pos p d) q (div_pos b d)
  intro k
  rw [div_div_div_cancel_right₀ d.ne']
  have f := floor_avg S X ne k
  rw [Int.cast_natCast] at f
  apply le_trans _ f
  apply sub_le_sub_left
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (estimate h p ne ht e k) d.le

end
end Neighbor

