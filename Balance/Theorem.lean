module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Upper
public import Balance.SmallBlocks
public import Balance.Width

@[expose] public section

/-!
# The second balance threshold for width two

* `WidthLE2` says that every three elements contain a comparable pair.
* `Pagoda` says that successive ordinal cuts only delimit singleton
  blocks or a two-element chain with a third, isolated element.
* `HasPair α d` asks for two distinct elements for which each of the
  two possible relative orders occurs with probability strictly above d.
  Probabilities use the finite uniform distribution on linear extensions.

The main theorem is `sharp_gap`. Every finite nonexceptional example
satisfies the strict inequality, and every larger threshold is impossible.
-/
namespace Balance
open Finset
open scoped Classical
noncomputable section

theorem gap_iff (α : Type*) [PartialOrder α] [DecidableEq α] [Fintype α]
    (w : WidthLE2 α) : HasPair α lam ↔ ¬Pagoda α := by
  obtain ⟨A,ch⟩ := w.two
  exact width_two_gap ch

theorem third_iff (α : Type*) [PartialOrder α] [DecidableEq α] [Fintype α]
    (w : WidthLE2 α) (nc : Nonchain α) (d : ℝ) (h : Pagoda α) :
    HasPair α d ↔ d < 1/3 := by
  obtain ⟨A,ch⟩ := w.two
  refine ⟨?_,width_two_thirds ch nc⟩
  rintro ⟨x,y,ne,p,q⟩
  by_contra! e
  exact h.no_pair ch ⟨x,y,ne,e.trans_lt p,e.trans_lt q⟩

def UniformGuarantee (d : ℝ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [DecidableEq α] [Fintype α],
    WidthLE2 α → ¬Pagoda α → HasPair α d

theorem sharp_gap (d : ℝ) :
    UniformGuarantee d ↔ d ≤ (10999528681 - 3105 * Real.sqrt 433) / 31531330288 := by
  change UniformGuarantee d ↔ d ≤ lam
  constructor
  · intro h
    by_contra! e
    obtain ⟨n,neg⟩ := examples_approach e
    refine neg (h _ (exampleBand (n+1)).chains.width ?_)
    exact (example_ind _).nonpagoda (by rw [example_size];omega)
  intro e α _ _ _ w ex
  obtain ⟨x,y,ne,p,q⟩ := (gap_iff α w).mpr ex
  exact ⟨x,y,ne,e.trans_lt p,e.trans_lt q⟩

#print axioms gap_iff
#print axioms third_iff
#print axioms sharp_gap
end
end Balance
