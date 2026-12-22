module

public import PreprintProofs.Aigner.Survival

@[expose] public section

/-! The six subintervals of §4. Separate kernel checks limit peak memory.
The inner loops skip a triple only when an earlier label has already
given the required contradiction. -/
namespace Aigner.Rank

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem t0 : test 0 = true := by decide +kernel
private theorem t1 : test 1 = true := by decide +kernel
private theorem t2 : test 2 = true := by decide +kernel
private theorem t3 : test 3 = true := by decide +kernel
private theorem t4 : test 4 = true := by decide +kernel
private theorem t5 : test 5 = true := by decide +kernel
theorem checked (j : Fin 6) : test j.val = true := by
  obtain ⟨j,hj⟩ := j
  change test j = true
  cases j
  · exact t0
  rename_i j
  cases j
  · exact t1
  rename_i j
  cases j
  · exact t2
  rename_i j
  cases j
  · exact t3
  rename_i j
  cases j
  · exact t4
  rename_i j
  cases j
  · exact t5
  rename_i j
  omega

end Aigner.Rank
