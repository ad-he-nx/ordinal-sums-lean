module

public import Independent.Rank
public import ApplyRunBounds
public import PreprintProofs.Aigner.Caps

@[expose] public section

/-! Rank tails, §5. The only distributional input is RankLC.
As in the manuscript, the specified upper bound for the mean rank
must refer to the point to which the score term is applied. -/
namespace Aigner.Tails
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x : P}

theorem tail_caps (lc : RankLC P) {a : Test} (mem : a ∈ tests)
    (bound : Runs.meanRank x ≤ base x+(a.h:ℚ)/1000) :
    (((extensions P).filter (fun f => Runs.rank x f > base x + a.s)).card:ℚ) /
      (extensions P).card ≤ (a.p:ℚ)/1000000 := by
  have eq : ((extensions P).filter (fun f => Runs.rank x f > base x + a.s)) =
      (extensions P).filter (fun f => base x + a.s ≤ (f x).val) := by
    ext f
    constructor
    · intro h
      obtain ⟨m,le⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨m,Nat.lt_succ_iff.mp le⟩
    · intro h
      obtain ⟨m,le⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨m,Nat.lt_succ_iff.mpr le⟩
  rw [eq]
  exact certified mem (ordered_tails lc x) bound

end Aigner.Tails
