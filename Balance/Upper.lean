module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.FirstPair

@[expose] public section

/-! This is an upper bound over every pair and a matching lower bound
witnessed by the first cut of each constructed poset. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

open Step

theorem half_ok (n : ℕ) :
    Limited (exampleValue n) (halfWord (n+1)) [1] (reflectedRow n) := by
  have le := (example_error n).1.le
  rw [halfWord]
  apply Limited.append
  · exact P_ok (at_P n) le
  rw [P_counts]
  exact (periods_ok ((from_middle n).weaken (by decide) le_rfl) n).mono le

theorem family_ok (n : ℕ) : Limited (exampleValue n) (family (n+1)) [1] [1] := by
  have e : backward (middle ++ reflect (halfWord (n+1))) [1] = reflectedRow n := by
    rw [back_append,backward_reflect];rfl
  have f : forward middle (forward (halfWord (n+1)) [1]) = reflectedRow n := by
    rw [reflectedRow,halfRow,←backward_reflect middle]
    rfl
  rw [family]
  apply Limited.append
  · rw [e];exact half_ok n
  apply Limited.append
  · rw [backward_reflect]
    exact (middle_ok (after_half n)).mono (example_error n).1.le
  rw [f];exact (half_ok n).reflect

theorem family_over (n : ℕ) {d : ℝ} (h : d < exampleValue n) :
    HasOver d (family (n+1)) := by
  rw [family_shape]
  refine ⟨[U],tailWord (n+1),1,rfl,?_⟩
  rw [tailWord,back_append,back_append _ (middle ++ _),back_append middle,
    backward_reflect]
  exact first_over (at_P n) h

/-- This characterization is equivalent to having balance constant
exactly exampleValue n. It does not require an argmax convention. -/
theorem example_exact (n : ℕ) (d : ℝ) :
    HasPair (Band.Person (exampleBand (n+1))) d ↔ d < exampleValue n := by
  have ch := (exampleBand (n+1)).chains
  have h := family_ok n
  rw [←family_encode] at h
  have b := ch.limited (lam_pos.trans (example_error n).1).le h
  constructor
  · rintro ⟨x,y,ne,l,r⟩
    by_contra! le
    exact b ⟨x,y,ne,le.trans_lt l,le.trans_lt r⟩
  intro le
  apply ch.from_cut
  rw [family_encode]
  exact family_over n le

theorem examples_approach {d : ℝ} (h : lam < d) :
    ∃ n : ℕ, ¬ HasPair (Band.Person (exampleBand (n+1))) d := by
  obtain ⟨n,e⟩ := exists_small_error h
  refine ⟨n,?_⟩
  rw [example_exact]
  exact not_lt_of_ge ((example_error n).2.trans e.le)

#print axioms example_exact
#print axioms examples_approach
end
end Balance
