module

public import PreprintProofs.Aigner.TailBudget
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Integer certificate for the decimal approximations in §5. It is
enough to verify a feasible numerator and the upward rounding. -/
namespace Aigner.Tails
open Finset
open scoped Classical

structure Test where
  row : ℕ
  label : ℕ
  column : ℕ
  weight : ℕ
  h : ℕ
  s : ℕ
  w : ℕ
  p : ℕ

def scaled (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 10000 * scaled w n + w^(n+1)

def Test.check (a : Test) : Bool :=
  decide (0 < a.weight ∧ 0 < a.w ∧ a.w ≤ 10000 ∧
    a.h*10000^a.s ≤ 1000*scaled a.w a.s ∧ 1000000*a.w^a.s ≤ a.p*10000^a.s)

lemma scaled_eq (w n : ℕ) :
    (scaled w n:ℚ) = 10000^n * ∑ j ∈ range (n+1), ((w:ℚ)/10000)^j := by
  induction n with
  | zero => simp [scaled]
  | succ n ih =>
    rw [scaled,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,sum_range_succ,ih,
      mul_add (10000^(n+1):ℚ),div_pow,mul_div_cancel₀ _ (by positivity)]
    rw [pow_succ (10000:ℚ)]
    ring

lemma Test.correct {a : Test} (h : a.check) :
    0 < (a.w:ℚ)/10000 ∧
    (a.h:ℚ)/1000 ≤ ∑ j ∈ range (a.s+1), ((a.w:ℚ)/10000)^j ∧
    ((a.w:ℚ)/10000)^a.s ≤ (a.p:ℚ)/1000000 := by
  obtain ⟨_,pos,_,low,high⟩ := of_decide_eq_true h
  have l : (a.h:ℚ)*10000^a.s ≤ 1000*(scaled a.w a.s:ℚ) := by exact_mod_cast low
  have r : 1000000*(a.w:ℚ)^a.s ≤ a.p*10000^a.s := by exact_mod_cast high
  rw [scaled_eq] at l
  refine ⟨div_pos (by exact_mod_cast pos) (by decide),?_,?_⟩
  · rw [div_le_iff₀ (by decide : (0:ℚ)<1000)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (10000:ℚ)^a.s)
    linarith only [l]
  · rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [r]

variable {P : Type} [Fintype P] [PartialOrder P] {x : P}

theorem Test.bound {a : Test} (ok : a.check) (rat : Rates (tail x))
    (h : Runs.meanRank x ≤ base x+(a.h:ℚ)/1000) :
    tail x a.s / (extensions P).card ≤ (a.p:ℚ)/1000000 :=
  cap rat (Test.correct ok).1 h (Test.correct ok).2.1 (Test.correct ok).2.2

end Aigner.Tails
