module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The numeric part of the delayed-rank estimate (5). This proof handles
the whole probability interval by inequalities over the rationals. It
does not need the subdivision into thousandths of one third.
-/
namespace Aigner.Rank

def D : ℚ := 1688/1000
def a : ℚ := 44/100
def b : ℚ := 938/10000
def C (t : ℚ) : ℚ := (1-3*t)/(4-3*t)
def L (r : ℚ) : ℚ := max (6666/10000*r) (7/10*r-72/1000)

theorem label_bound {w M : ℚ} {i : ℕ} (hw : b*w ≤ 1+D-a)
    (hm : M ≤ 10/3) (hi : (i:ℚ) ≤ w+M+D) : w < 24 ∧ i ≤ 29 := by
  have x : w < 24 := by unfold a b D at hw; linarith
  have u : (i:ℚ) < 30 := by unfold D at hi; linarith
  exact ⟨x,Nat.le_of_lt_succ (by exact_mod_cast u : i < 30)⟩

theorem finite_tail_bound : (2:ℚ)*(24+10/3-2)-1 < 60 := by norm_num

def Settings (M E r : ℚ) : Prop :=
  (M = 8/3 ∧ E = 341/100 ∧ r = 16) ∨ (M = 10/3 ∧ E = 362/100 ∧ r = 17)

def minor (t : ℚ) := 1/4-5*t/8
def slope (t : ℚ) := (1+b)*(1+minor t)

lemma minor_le {t : ℚ} (lo : 0 ≤ t) (hi : t ≤ 11/100) : minor t ≤ C t := by
  unfold minor C
  apply (le_div_iff₀ (by linarith : 0 < 4-3*t)).mpr
  linarith only [lo,mul_nonneg lo (sub_nonneg.mpr hi)]

lemma slope_bounds {t : ℚ} (lo : 0 ≤ t) (hi : t ≤ 11/100) :
    1 ≤ slope t ∧ slope t*(7/10) ≤ 1 := by
  unfold slope b minor
  constructor <;> linarith

def line (E t x : ℚ) := 7/10*x+E-72/1000+12*t
def margin (M t x A : ℚ) := slope t*(A-M)+M+a+(1+b)/3-(x+2+D)
def cross (E t : ℚ) := (E-72/1000+12*t+D)*10/3

lemma upper_side {M t x z A : ℚ} (sl : 1 ≤ slope t)
    (hx : z ≤ x) (hA : x-D ≤ A) : margin M t z (z-D) ≤ margin M t x A := by
  unfold margin
  linarith only [hx,hA,mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr hx),
    mul_nonneg (by linarith : 0 ≤ slope t) (sub_nonneg.mpr hA)]

lemma lower_side {M t E x z A : ℚ} (sl : 1 ≤ slope t) (su : slope t*(7/10) ≤ 1)
    (hx : x ≤ z) (hA : line E t x ≤ A) :
    margin M t z (line E t z) ≤ margin M t x A := by
  unfold margin
  have hh := mul_nonneg (by linarith : 0 ≤ slope t) (sub_nonneg.mpr hA)
  unfold line at hh ⊢
  linarith only [hh,mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr hx)]

lemma intersection {M E r t : ℚ} (s : Settings M E r) (lo : 1/200 ≤ t)
    (hi : t ≤ 11/100) : 0 < margin M t (cross E t) (cross E t-D) := by
  have conc := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  rcases s with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    unfold margin slope minor cross a b D <;> linarith only [conc,lo]

lemma positive_margin {M E r t x A : ℚ} (s : Settings M E r)
    (lo : 0 ≤ t) (hi : t ≤ 11/100) (gap : x ≤ r ∨ r+1 ≤ x)
    (l : line E t x ≤ A) (u : x-D ≤ A) :
    0 < margin M t x A := by
  obtain ⟨sl,su⟩ := slope_bounds lo hi
  rcases gap with small | big
  · apply lt_of_lt_of_le _ (lower_side sl su small l)
    have conc := mul_nonneg lo (sub_nonneg.mpr hi)
    rcases s with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      unfold margin slope minor line a b D <;> linarith only [lo,conc]
  rcases le_or_gt t (1/200) with low | high
  · apply lt_of_lt_of_le _ (upper_side sl big u)
    rcases s with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      unfold margin slope minor a b D <;> linarith only [low]
  have pos := intersection s high.le hi
  rcases le_or_gt (cross E t) x with z | z
  · exact lt_of_lt_of_le pos (upper_side sl z u)
  have he : cross E t - D = line E t (cross E t) := by unfold line cross; ring
  rw [he] at pos
  exact lt_of_lt_of_le pos (lower_side sl su z.le l)

/-- Apply (1), the displacement and span estimates and the gap at y.
Here x=y−1, t is the exceptional probability B and e is the upper
bound on it coming from the two indicator variables in (5). -/
theorem delayed_rank {M E r A h kMean t e : ℚ} {k x : ℕ}
    (s : Settings M E r) (hk : 7 ≤ k) (uk : k ≤ 10) (hx : k ≤ x)
    (prob : 0 ≤ t) (events : t ≤ e)
    (disp : kMean ≤ (k:ℚ)+D) (dispX : (x:ℚ)-D ≤ A)
    (span : kMean+L ((x:ℚ)-k) ≤ A)
    (prev : A+1/3+C t*(A-M) ≤ h)
    (next : h+a+b*(h-M) ≤ (x:ℚ)+2+D) :
    kMean ≤ 7/10*k+E+12*e := by
  by_contra! contra
  have small : t ≤ 11/100 := by
    have low : 341/100 ≤ E := by rcases s with H|H <;> linarith [H.2.1]
    have lim : (k:ℚ) ≤ 10 := by exact_mod_cast uk
    unfold D at disp
    linarith
  have bound : M ≤ 10/3 := by rcases s with H|H <;> linarith [H.1]
  have am : M ≤ A := by
    have lo : (7:ℚ) ≤ x := by exact_mod_cast hk.trans hx
    unfold D at dispX
    linarith
  have split : (x:ℚ) ≤ r ∨ r+1 ≤ (x:ℚ) := by
    rcases s with H|H
    · rw [H.2.2]
      exact_mod_cast (show x ≤ 16 ∨ 16+1 ≤ x by omega)
    · rw [H.2.2]
      exact_mod_cast (show x ≤ 17 ∨ 17+1 ≤ x by omega)
  have ll : line E t x ≤ A := by
    have hm := le_max_right (6666/10000*((x:ℚ)-k)) (7/10*((x:ℚ)-k)-72/1000)
    unfold L at span
    unfold line
    linarith
  have hm := positive_margin s prob small split ll dispX
  have le := mul_le_mul_of_nonneg_right (minor_le prob small) (sub_nonneg.mpr am)
  unfold margin slope b at hm
  unfold b at next
  linarith only [hm,le,prev,next]

end Aigner.Rank
