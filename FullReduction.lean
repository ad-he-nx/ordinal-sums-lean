module

public import Independent.Bounds
public import Independent.Start
public import Independent.UpperRank

@[expose] public section

/-! The general classification, conditional on three explicitly named inputs.
The restricted classification Aigner.Front.classify uses none of them. -/
namespace Aigner.Runs
open Majority

/-- The outstanding part of the early-prefix argument. The four numerical
estimates and the structural condition are separate. A structural argument
is needed here only when some losing minimum belongs to a three-element
antichain. In that case the first two majority labels must be the only
minima, and at most one point may have the first alone as predecessor. -/
def PrefixInput : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P], AtMost P (1/3) →
    (¬ ∃ x : P, ∀ v, x ≤ v) → 10 ≤ Fintype.card P → (∃ t : P, ∀ u, u ≤ t) →
    Numerical P ∧ (Difficult P → FirstTwo P)

lemma recover_estimates (prefixes : PrefixInput) : EstimateInput := by
  intro P _ _ b no len top
  obtain ⟨num,branch⟩ := prefixes P b no len top
  obtain ⟨t,_⟩ := top
  obtain ⟨x,y,z,ix,iy,iz,o⟩ := recover ⟨t⟩ no b branch
  exact ⟨num,x,y,z,ix,iy,iz,o.min₂,o.xz,o.other⟩

theorem classification_from_integer_tests (early : PrefixInput)
    (lc : ∀ (Q : Type) [Fintype Q] [PartialOrder Q], Tails.RankLC Q)
    (tests : Scores.IntegerTests)
    (P : Type) [Fintype P] [PartialOrder P] (nc : ∃ u v : P, ¬ u ≤ v ∧ ¬ v ≤ u) :
    (AtMost P (1/3) ↔ HasBalance P (1/3)) ∧ (HasBalance P (1/3) ↔ Decomposes P) ∧
    (HasBalance P (1/3) → width P = 2) :=
  classification_from_estimates (recover_estimates early) lc (Scores.checks_of_integers tests) P nc

end Aigner.Runs

