module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Corridor

@[expose] public section

namespace Balance
open Step

def LC (f : Row) : Prop := ∀ i, at0 (0::f) i * at0 f (i+1) ≤ (at0 f i)^2

theorem positive.nonneg {f : Row} (h : positive f) (i : ℕ) : 0 ≤ at0 f i := by
  by_cases hi : i < f.length
  · exact (h i hi).le
  · rw [at0_out (by omega)]

theorem positive.prev {f : Row} (h : positive f) (i : ℕ) : 0 ≤ at0 (0::f) i := by
  cases i with
  | zero => exact le_rfl
  | succ k => exact h.nonneg k

theorem positive.push {f : Row} (pos : positive f) (s : Step) (hf : 0 < f.length) :
    positive (Balance.push s f) := by
  intro i hi
  rw [push_at s f i hi]
  by_cases h : i+s.left < f.length
  · exact add_pos_of_nonneg_of_pos (pos.prev _) (pos _ h)
  · rw [len_push] at hi
    have bound : s.right ≤ 1 := by cases s <;> decide
    rw [show i+s.left=(f.length-1)+1 by omega,at0_cons_succ]
    exact add_pos_of_pos_of_nonneg (pos _ (by omega)) (pos.nonneg _)

theorem log_four (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (ab : a*c ≤ b^2) (bc : b*d ≤ c^2) : (a+b)*(c+d) ≤ (b+c)^2 := by
  have z : a*d ≤ b*c := by
    apply le_of_mul_le_mul_left _ hb
    nlinarith [mul_le_mul_of_nonneg_left bc ha,mul_le_mul_of_nonneg_right ab hc.le]
  nlinarith

theorem LC.push {f : Row} (lc : LC f) (pos : positive f) (s : Step) :
    LC (Balance.push s f) := by
  intro i
  by_cases h : i+1 < (Balance.push s f).length
  · cases i with
    | zero => simp [sq_nonneg]
    | succ i =>
      have h0 : i<(Balance.push s f).length := by omega
      have h1 : i+1<(Balance.push s f).length := by omega
      rw [at0_cons_succ,push_at _ _ _ h0,push_at _ _ _ h,push_at _ _ _ h1,
          show i+1+s.left=i+s.left+1 by omega,
          show i+1+1+s.left=i+s.left+1+1 by omega,at0_cons_succ,at0_cons_succ]
      have y : s.right ≤ 1 := by cases s <;> decide
      rw [len_push] at h
      exact log_four _ _ _ _ (pos.prev _) (pos _ (by omega)) (pos _ (by omega))
        (lc _) (by simpa only [at0_cons_succ] using lc (i+s.left+1))
  · rw [at0_out (i:=i+1) (v:=Balance.push s f) (by omega),mul_zero]
    exact sq_nonneg _

theorem pos_one : positive [1] := by
  intro i hi
  simp only [List.length_cons,List.length_nil] at hi
  rw [show i=0 by omega]; decide

theorem lc_one : LC [1] := by
  intro i
  rw [at0_out (v:=[1]) (i:=i+1) (by simp),mul_zero]
  exact sq_nonneg _

theorem dual_width {s : Step} {f g : Row} (h : g.length = (push s f).length)
    (hf : 0 < f.length) : (push s.dual g).length = f.length := by
  cases s <;> simp [Step.dual,Step.left,Step.right] at h ⊢ <;> omega

theorem step01 (s : Step) : s.left ≤ 1 ∧ s.right ≤ 1 := by cases s <;> decide
end Balance
