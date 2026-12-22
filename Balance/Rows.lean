module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

/-! Integer rows. The two coordinates of a step record the changes in
the lower and upper endpoints of a layer, measured in numbers of A's. -/
namespace Balance

abbrev Row := List ℤ
inductive Step | L | U | D | R deriving DecidableEq, Repr, Inhabited
open Step

def Step.left : Step → ℕ
  | L | U => 0
  | D | R => 1

def Step.right : Step → ℕ
  | L | D => 0
  | U | R => 1

def Step.dual : Step → Step
  | L => R
  | R => L
  | U => D
  | D => U

def at0 (x : Row) (i : ℕ) : ℤ := x.getD i 0

@[simp] theorem at0_nil (i : ℕ) : at0 [] i = 0 := by simp [at0]
@[simp] theorem at0_cons_zero (a : ℤ) (x : Row) : at0 (a::x) 0 = a := rfl
@[simp] theorem at0_cons_succ (a : ℤ) (x : Row) (i : ℕ) :
    at0 (a::x) (i+1) = at0 x i := rfl

theorem at0_out {v : Row} {i : ℕ} (h : v.length ≤ i) : at0 v i = 0 := by
  simp [at0, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem at0_in {v : Row} {i : ℕ} (h : i < v.length) : at0 v i = v[i] := by
  simp [at0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem at0_append0 (v : Row) (i : ℕ) : at0 (v ++ [0]) i = at0 v i := by
  induction v generalizing i with
  | nil => cases i <;> simp
  | cons a l ih => cases i <;> simp [ih]

def pairwiseSum : Row → Row
  | a::b::v => (a+b)::pairwiseSum (b::v)
  | _ => []

def push : Step → Row → Row
  | L, v => pairwiseSum (0::v)
  | U, v => pairwiseSum (0::(v ++ [0]))
  | D, v => pairwiseSum v
  | R, v => pairwiseSum (v ++ [0])

def forward (w : List Step) (x : Row) : Row := w.foldl (fun a s => push s a) x
def backward (w : List Step) (x : Row) : Row := w.foldr (fun s a => push s.dual a) x

@[simp] theorem fwd_cons (s : Step) (w : List Step) (x : Row) :
    forward (s::w) x = forward w (push s x) := rfl
@[simp] theorem back_cons (s : Step) (w : List Step) (x : Row) :
    backward (s::w) x = push s.dual (backward w x) := rfl
@[simp] theorem fwd_nil (v : Row) : forward [] v = v := rfl
@[simp] theorem back_nil (v : Row) : backward [] v = v := rfl
theorem fwd_append (w u : List Step) (x : Row) :
    forward (w ++ u) x = forward u (forward w x) := by simp [forward]
theorem back_append (w u : List Step) (x : Row) :
    backward (w ++ u) x = backward w (backward u x) := by simp [backward]

@[simp] theorem len_pair (v : Row) : (pairwiseSum v).length = v.length - 1 := by
  induction v with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t => simp [pairwiseSum, ih]

@[simp] theorem len_push (s : Step) (v : Row) :
    (push s v).length = v.length + s.right - s.left := by
  cases s <;> simp [push,Step.left,Step.right]

theorem pair_at (v : Row) (i : ℕ) (h : i < (pairwiseSum v).length) :
    at0 (pairwiseSum v) i = at0 v i + at0 v (i+1) := by
  induction v generalizing i with
  | nil => simp at h
  | cons x l ih =>
    cases l with
    | nil => simp at h
    | cons y u =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [pairwiseSum,at0_cons_succ]
        apply ih
        simpa using h

theorem push_at (s : Step) (v : Row) (i : ℕ) (h : i < (push s v).length) :
    at0 (push s v) i = at0 (0::v) (i+s.left) + at0 v (i+s.left) := by
  cases s <;> simp only [push] at h ⊢ <;> rw [pair_at _ _ h] <;>
    simp [Step.left, at0_append0]
  cases i <;> simp [at0_append0]

def dot : Row → Row → ℤ
  | a::v,b::w => a*b + dot v w
  | _,_ => 0

@[simp] theorem dot_nil (v : Row) : dot v [] = 0 := by cases v <;> rfl

theorem dot_flip (x y : Row) : dot x y = dot y x := by
  induction x generalizing y with
  | nil => simp [dot]
  | cons a v ih =>
    cases y with
    | nil => rfl
    | cons b w => rw [dot,dot,mul_comm a,ih]

theorem dot_append0 (x y : Row) : dot (x++[0]) y = dot x y := by
  induction x generalizing y with
  | nil => cases y <;> simp [dot]
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => simp [dot,ih]

theorem dot_pair (x y : Row) (h : x.length = y.length + 1) :
    dot (pairwiseSum x) y = dot x y + dot x.tail y := by
  induction y generalizing x with
  | nil => simp
  | cons b y ih =>
    cases x with
    | nil => simp at h
    | cons a x =>
      cases x with
      | nil => simp at h
      | cons c x =>
        simp only [List.length_cons] at h
        have r := ih (c::x) (by simpa using h)
        simp only [pairwiseSum,dot,List.tail_cons]
        rw [r, List.tail_cons]
        ring

theorem dot_push (s : Step) (x y : Row) (h : y.length = (push s x).length)
    (hx : 0 < x.length) : dot (push s x) y = dot x (push s.dual y) := by
  cases s <;> simp only [len_push,Step.left,Step.right] at h <;>
    simp only [push,Step.dual] <;>
    rw [dot_flip x (pairwiseSum _), dot_pair _ _ (by simp_all only [List.length_cons, List.length_append, List.length_nil]; omega), dot_pair _ _ (by simp_all only [List.length_cons, List.length_append, List.length_nil]; omega)]
  · rw [dot_append0]
    cases y with
    | nil => simp at h; omega
    | cons a y => simp [dot,dot_append0,dot_flip x,add_comm]
  · cases y with
    | nil => simp at h
    | cons a y => simp [dot,dot_append0,dot_flip x]; ring
  · cases x with
    | nil => simp at hx
    | cons a x =>
      simp only [List.tail_cons,dot_append0]
      rw [dot_flip _ (a::x), dot_flip y]
      simp [dot]
      rw [dot_flip x (y++[0]),dot_append0,dot_flip y x]
      ring
  · rw [dot_append0]
    cases x with
    | nil => simp at hx
    | cons a x => simp [dot,dot_append0,dot_flip y,add_comm]
end Balance
