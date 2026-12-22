module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Section 6. Arbitrary exterior orders. The same recursion is interpreted
twice. In the first interpretation a list retains each named/exterior
interleaving and its score. In the second, only (count,total) is kept.
The proof that the two agree uses no assumption on a maximum depth. -/
namespace Aigner.Observations
open Finset
open scoped Classical

variable {n : ℕ}
abbrev State (n : ℕ) := Finset (Fin n)
abbrev Table (n : ℕ) (α : Type) := State n → α
abbrev Batch := ℤ × ℤ
abbrev Word (n : ℕ) := List (Option (Fin n)) × ℤ

structure Row (n : ℕ) where
  pred : Fin n → State n
  first : State n → Prop
  q : State n
  horizon : ℕ
  z : ℤ
  mark : ℤ
  rank : Fin n → ℕ
  tail : Fin n → Fin n → ℕ
  inv : Fin n → Fin n → ℤ

def Row.ideal (s : Row n) (U : State n) := ∀ i ∈ U, s.pred i ⊆ U

noncomputable def Row.last (s : Row n) (U : State n) :=
  (U.filter fun i => s.ideal (U.erase i)).toList

lemma Row.member {s : Row n} {U : State n} {i : Fin n} (hi : i ∈ s.last U) : i ∈ U := by
  simp only [last,Finset.mem_toList,Finset.mem_filter] at hi
  exact hi.1

def Row.charge (s : Row n) (k : ℕ) (U : State n) (i : Fin n) : ℤ :=
  let r := k + U.card
  (r : ℤ)*s.rank i +
    (∑ m : Fin n, if s.horizon+1+m.val < r then (s.tail i m : ℤ) else 0) +
    ∑ j ∈ U, if i < j then s.inv i j else 0

def Row.fee (s : Row n) (k : ℕ) (U : State n) : ℤ :=
  if k = 0 ∧ ¬ s.q ⊆ U then s.mark else 0

lemma Row.monotone (s : Row n) {k l : ℕ} (le : k ≤ l) (U : State n) (i : Fin n) :
    s.charge k U i ≤ s.charge l U i := by
  unfold charge
  dsimp only
  refine add_le_add_left (add_le_add ?_ ?_) _
  · exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  · apply Finset.sum_le_sum
    intro m _
    split_ifs <;> omega

structure Ops (n : ℕ) (α : Type) where
  empty : α
  pair : α → α → α
  put : Option (Fin n) → ℤ → α → α

def shift (c : ℤ) (x : Batch) : Batch := (x.1,x.2+x.1*c)

def numbers (n : ℕ) : Ops n Batch :=
  ⟨(0,0),fun x y => (x.1+y.1,x.2+y.2),fun _ => shift⟩

def words (n : ℕ) : Ops n (List (Word n)) :=
  ⟨[],List.append,fun i c => List.map (fun x => (i :: x.1,x.2+c))⟩

def tally (xs : List (Word n)) : Batch :=
  (xs.length,(xs.map Prod.snd).sum)

lemma tally_append (xs ys : List (Word n)) :
    tally (xs ++ ys) = (numbers n).pair (tally xs) (tally ys) := by
  simp [tally,numbers]

lemma tally_put (xs : List (Word n)) (i : Option (Fin n)) (c : ℤ) :
    tally ((words n).put i c xs) = shift c (tally xs) := by
  induction xs with
  | nil => simp [tally,shift,words]
  | cons x xs ih =>
    change tally ((i :: x.1,x.2+c) :: (words n).put i c xs) = _
    have eq := congrArg Prod.snd ih
    simp only [tally,shift] at eq
    simp only [tally,List.length_cons,List.map_cons,List.sum_cons,shift,eq,Prod.mk.injEq]
    constructor
    · simp [words]
    · push_cast
      ring

variable {α : Type}

/-- Entries of a word are stored last first. Fuel only limits the
number of *named* points after the last exterior point. -/
noncomputable def Row.fill (s : Row n) (ops : Ops n α) (k : ℕ) (g : State n)
    (seed : Table n α) : ℕ → Table n α
  | 0, _ => ops.empty
  | d+1, U =>
    if g ⊆ U then (s.last U).foldr (fun i a => ops.pair
      (ops.put (some i) (s.charge k U i) (s.fill ops k g seed d (U.erase i))) a) (seed U)
    else ops.empty

noncomputable def Row.advance (s : Row n) (ops : Ops n α) (k : ℕ) (g : State n)
    (B : Table n α) : Table n α :=
  s.fill ops (k+1) g (fun U => ops.put none (s.fee k U) (B U)) (n+1)

noncomputable def Row.run (s : Row n) (ops : Ops n α) :
    ℕ → List (State n) → Table n α → Table n α
  | _, [], B => B
  | k, g :: gs, B => s.run ops (k+1) gs (s.advance ops k g B)

noncomputable def Row.initial (s : Row n) : Table n Batch :=
  s.fill (numbers n) 0 ∅ (fun U => if U = ∅ then (1,s.z) else (0,0)) (n+1)

noncomputable def Row.strings (s : Row n) (gs : List (State n)) : List (Word n) :=
  s.run (words n) 0 gs
    (s.fill (words n) 0 ∅ (fun U => if U = ∅ then [([],s.z)] else []) (n+1)) univ

theorem Row.fill_tally (s : Row n) (k : ℕ) (g : State n) (d : ℕ)
    {A : Table n (List (Word n))} {B : Table n Batch} (h : ∀ U, tally (A U) = B U)
    (U : State n) : tally (s.fill (words n) k g A d U) = s.fill (numbers n) k g B d U := by
  induction d generalizing U with
  | zero => rfl
  | succ d ih =>
    rw [fill,fill]
    by_cases sub : g ⊆ U
    · rw [ite_eq_left sub,ite_eq_left sub]
      induction s.last U with
      | nil => exact h U
      | cons i l hl =>
        rw [List.foldr_cons,List.foldr_cons]
        change tally (_ ++ _) = _
        rw [tally_append,tally_put,ih,hl]
        rfl
    · rw [ite_eq_right sub,ite_eq_right sub]
      rfl

theorem Row.run_tally (s : Row n) (k : ℕ) (gs : List (State n))
    {A : Table n (List (Word n))} {B : Table n Batch} (h : ∀ U, tally (A U) = B U)
    (U : State n) : tally (s.run (words n) k gs A U) = s.run (numbers n) k gs B U := by
  induction gs generalizing k A B with
  | nil => exact h U
  | cons g gs ih =>
    rw [run,run]
    apply ih
    apply s.fill_tally
    intro V
    rw [tally_put,h]
    rfl

theorem Row.exact_total (s : Row n) (gs : List (State n)) :
    tally (s.strings gs) = s.run (numbers n) 0 gs s.initial univ := by
  apply s.run_tally
  apply s.fill_tally
  intro V
  split_ifs <;> simp [tally]

end Aigner.Observations
