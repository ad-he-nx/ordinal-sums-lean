module

public import PreprintProofs.Aigner.Trials
public import PreprintProofs.Aigner.Common

@[expose] public section

/-! Section 4, final contradiction from the three label estimates and
the survival lower bound. The rank estimates are explicit inputs. -/
namespace Aigner.Rank

def Common (t : ℚ) (y₁ y₂ y₃ : ℕ) (h : ℕ → ℚ) : Prop :=
  let M := meanBound t
  let B := exceptional t
  Transition M B 8 y₁ (h 8) (h y₁) (h (y₁-1)) ∧
  Transition M B y₁ y₂ (h y₁) (h y₂) (h (y₂-1)) ∧
  Transition M B y₂ y₃ (h y₂) (h y₃) (h (y₃-1))

/-- The rank estimates at the actual probability imply the bounds
used in that probability’s tested subinterval. -/
theorem occurs_by_eight {t : ℚ} {y₁ y₂ y₃ : ℕ} (h : ℕ → ℚ)
    (lo : 7/100 ≤ t) (hi : t ≤ 1) (m : y₁ < y₂) (n : y₂ < y₃) (u : y₃ ≤ 29)
    (survives : 8 < y₁ → H (runRatio t) ≤ h 8)
    (est : 8 < y₁ → Common t y₁ y₂ y₃ h) : y₁ ≤ 8 := by
  by_contra! l
  obtain ⟨j,a,b⟩ := subinterval lo hi
  obtain ⟨one,two,three⟩ := est l
  have pos : 0 ≤ left j.val := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have all : ∀ i : Fin 6, right i.val ≤ 1 := by decide +kernel
  have up : right j.val ≤ 1 := all j
  have tp := pos.trans a
  have cb := coeff (tp.trans b) up
  have he := (H_mono pos a).trans (survives l)
  exact no_three (checked j) cb he l m n u (one.weaken tp b up l)
    (two.weaken tp b up (l.trans m)) (three.weaken tp b up ((l.trans m).trans n))

end Aigner.Rank
