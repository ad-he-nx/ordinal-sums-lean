module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Checker

@[expose] public section

/- Problem data. Compare with the mathematical statement. -/
namespace Balance
open Step

def P : List Step := [U,L,U,D,R,L,U,D,R,U,L,D,R,U,L,D,U,R,R,L,L,L,R,R,D]
def Q : List Step := [U,L,D,R,L,U,D,R]
def cap : List Step := [L,U,D,R,L,U,D,R,U,L,D,R,U,L,D,U,R,R,L,L,L,R,R,D,U,L,D,R,L,U,D,R]
def first : Box := ⟨[1,1],[1,1],0,[[num,num-den]]⟩
def cycleBox : Box := ⟨[1000,536],[1000,538],0,[[-33,50],[37,-50]]⟩
theorem words : U::cap = P ++ Q := by decide
end Balance
