module

public import PreprintProofs.Aigner.Delayed

@[expose] public section

/-! The three-label survival test of §4. Use rational values throughout.
The recursive test prunes all completions as soon as the current
label contradicts the upper bound. -/
namespace Aigner.Rank

def term (E : ℚ) (r : ℕ) : ℚ :=
  5+r-(2-E)*(1-E)^r + L (5-r)

def H (E : ℚ) : ℚ := (term E 1 + term E 2 + term E 3 + term E 4 + term E 5)/5

def runRatio (t : ℚ) := t/(1+t)
def meanBound (t : ℚ) := 8/3+2*t/3
def exceptional (t : ℚ) := 2*t/(3+3*t)

def edge : ℕ → ℕ
  | 0 => 7
  | 1 => 15
  | 2 => 23
  | 3 => 30
  | 4 => 40
  | 5 => 55
  | _ => 100

def left (j : ℕ) : ℚ := edge j / (100 : ℚ)
def right (j : ℕ) : ℚ := left (j+1)

def prevBound (M : ℚ) (i y : ℕ) (h : ℚ) : ℚ :=
  let x := y-1
  let A := max ((x:ℚ)-D) (h+L (x-i:ℕ))
  if 8 < i ∧ i < x then max A (h+a+b*(h-M)+L (x-i-1:ℕ)) else A

def step (M B : ℚ) (i y : ℕ) (h : ℚ) : ℚ :=
  let A := prevBound M i y h
  let base := max ((y:ℚ)-D) ((A+a-b*M)/(1-b))
  max base (A+1/3+C (if i=8 then 0 else B)*(A-M))

def trials (M B : ℚ) : ℕ → ℕ → ℚ → Bool
  | 0, _, _ => false
  | k+1, i, h =>
    (List.range' (i+1) (29-k-i)).all fun y =>
      let hy := step M B i y h
      decide ((y:ℚ)+1+D < hy+a+b*(hy-M)) || trials M B k y hy

def test (j : ℕ) :=
  trials (meanBound (right j)) (exceptional (right j)) 3 8 (H (runRatio (left j)))

end Aigner.Rank
