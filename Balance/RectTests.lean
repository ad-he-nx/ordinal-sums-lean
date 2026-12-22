module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Corners

@[expose] public section

/-! These four finite computations prove uniform estimates for whole
intervals of ratios, not just for a finite number of example posets. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

open Step
def middle : List Step := [U,D]
def opening := P.drop 2
def seedRow : Row := [391716,274344]
def seedRow₂ : Row := [136647,95703]

theorem P_shape : P=U::L::opening := rfl
theorem P_counts : forward P [1] = seedRow := by decide +kernel
theorem P_minority : forward (L::opening) [0,1] = seedRow₂ := by decide +kernel
theorem P_align : aligned 2 (L::opening) 2 = true := by decide +kernel

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem mid_test :
    rectangle middle [1000,536] [1000,538] [1000,536] [1000,538] := by decide +kernel
theorem q_test :
    rectangle Q [1000,536] [1000,538] [1000,738] [1000,819] := by decide +kernel
theorem q_first_test :
    rectangle Q seedRow seedRow [1000,738] [1000,819] := by decide +kernel
theorem p_test :
    rectangle opening [1,2] [1,2] [1000,738] [1000,739] := by decide +kernel

end
end Balance
