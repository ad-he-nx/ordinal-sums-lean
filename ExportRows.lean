module

public import Independent.Reduction
public meta import Independent.Reduction

@[expose] public section

/-! Print the integer input to the arithmetic verifier directly from
the same rows as in the statement of IntegerTests. -/
open Aigner.Runs.Scores Aigner.Observations

def mask {n : ℕ} (u : State n) : ℕ :=
  ((List.finRange n).map fun i => if i ∈ u then 2^i.val else 0).sum

def fields {n : ℕ} (j : ℕ) (s : Row n) : List String :=
  let ids := List.finRange n
  [toString j,toString n,toString s.horizon,toString (mask s.q),
    toString s.z,toString s.mark] ++
    ids.map (fun i => toString (mask (s.pred i))) ++
    ids.map (fun i => toString (s.rank i)) ++
    ids.flatMap (fun i => ids.map fun l => toString (s.inv i l)) ++
    ids.flatMap (fun i => ids.map fun l => toString (s.tail i l))

def main : IO Unit := do
  for c in packets, j in [1:packets.length+1] do
    IO.println (String.intercalate " " (fields j c.row))

