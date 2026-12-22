module

public import Independent.Charges

@[expose] public section

/-!
The sparse coefficients are compiled one term at a time. Row indices here
are one-based for points and zero-based for tail offsets. All amounts are
integers, in units of one three-millionth.
-/
namespace Aigner.Runs.Scores
open Observations Finset
open scoped Classical
noncomputable section

structure Coeff where
  z : ℤ := 0
  mark : ℤ := 0
  weight : ℕ → ℕ := fun _ => 0
  tail : ℕ → ℕ → ℕ := fun _ _ => 0
  inv : ℕ → ℕ → ℤ := fun _ _ => 0

namespace Coeff
def plus (c b : Coeff) : Coeff where
  z := c.z + b.z
  mark := c.mark + b.mark
  weight i := c.weight i + b.weight i
  tail i j := c.tail i j + b.tail i j
  inv i j := c.inv i j + b.inv i j

def constant (z : ℤ) : Coeff := {z := z}
def marked (a : ℤ) : Coeff := {mark := a}
def position (i a : ℕ) : Coeff := {weight := fun j => if j = i then a else 0}
def excess (i j a : ℕ) : Coeff :=
  {tail := fun p q => if p = i then if q = j then a else 0 else 0}
def flip (i j : ℕ) (a : ℤ) : Coeff :=
  {inv := fun p q => if p = i then if q = j then a else 0 else 0}

variable (n h : ℕ) (r : ℕ → ℕ) (D : Prop)
def value (c : Coeff) : ℤ :=
  c.z + (if D then c.mark else 0) +
  (∑ i : Fin n, (r (i.val+1) : ℤ)*c.weight (i.val+1)) +
  (∑ i : Fin n, ∑ j : Fin n,
     if h+1+j.val < r (i.val+1) then (c.tail (i.val+1) j.val : ℤ) else 0) +
  (∑ i : Fin n, ∑ j : Fin n,
     if i < j ∧ r (j.val+1) < r (i.val+1) then c.inv (i.val+1) (j.val+1) else 0)

lemma value_plus (c b : Coeff) :
    value n h r D (c.plus b) = value n h r D c + value n h r D b := by
  have split (p : Prop) [Decidable p] (x y : ℤ) :
      (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split <;> simp
  simp only [value,plus,Nat.cast_add,mul_add,split,sum_add_distrib]
  ring

@[simp] lemma value_zero : value n h r D {} = 0 := by simp [value]
@[simp] lemma value_constant (c : ℤ) : value n h r D (constant c) = c := by simp [value,constant]
@[simp] lemma value_marked (c : ℤ) :
    value n h r D (marked c) = if D then c else 0 := by simp [value,marked]

lemma value_position {i : ℕ} (a : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) :
    value n h r D (position i a) = (r i : ℤ)*a := by
  simp only [value,position,ite_self,sum_const_zero,zero_add,add_zero]
  let p : Fin n := ⟨i-1,by omega⟩
  have e : p.val+1 = i := by dsimp [p]; omega
  rw [sum_eq_single p]
  · simp [e]
  · intro j _ ne
    have d : j.val+1 ≠ i := fun t => ne (Fin.ext (by omega))
    simp [d]
  · simp

lemma value_excess {i j : ℕ} (a : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) (lt : j < n) :
    value n h r D (excess i j a) = if h+1+j < r i then (a : ℤ) else 0 := by
  simp only [value,excess,ite_self,Nat.cast_zero,mul_zero,sum_const_zero,zero_add,add_zero]
  let p : Fin n := ⟨i-1,by omega⟩
  have e : p.val+1 = i := by dsimp [p]; omega
  rw [sum_eq_single p]
  · rw [sum_eq_single (⟨j,lt⟩ : Fin n)]
    · simp [e]
    · intro k _ ne
      have d : k.val ≠ j := fun t => ne (Fin.ext t)
      simp [d]
    · simp
  · intro k _ ne
    have d : k.val+1 ≠ i := fun t => ne (Fin.ext (by omega))
    simp [d]
  · simp

lemma value_flip {i j : ℕ} (a : ℤ) (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ n) :
    value n h r D (flip i j a) = if r j < r i then a else 0 := by
  simp only [value,flip,ite_self,Nat.cast_zero,mul_zero,sum_const_zero,zero_add,add_zero]
  let p : Fin n := ⟨i-1,by omega⟩
  let q : Fin n := ⟨j-1,by omega⟩
  have e : p.val+1 = i := by dsimp [p]; omega
  have f : q.val+1 = j := by dsimp [q]; omega
  have pq : p < q := by omega
  rw [sum_eq_single p]
  · rw [sum_eq_single q]
    · simp [e,f,pq]
    · intro k _ ne
      have d : k.val+1 ≠ j := fun t => ne (Fin.ext (by omega))
      simp [d]
    · simp
  · intro k _ ne
    have d : k.val+1 ≠ i := fun t => ne (Fin.ext (by omega))
    simp [d]
  · simp

end Coeff


open Coeff Shuffle
def markedLabel (q : ℕ) := if q = 0 then 0 else if q = 2 ∨ q = 3 then 2 else 3

def Atom.compile (q n a : ℕ) : Atom → Coeff
  | .cap i b _ => (position i (3000000*a)).plus (constant (-(3000*a*b : ℤ)))
  | .inv i j => (flip i j (3000000*a)).plus (constant (-(1000000*a : ℤ)))
  | .rev12 => (flip 1 2 (-(3000000*a : ℤ))).plus (constant (1000000*a))
  | .rev23 => (flip 2 3 (-(3000000*a : ℤ))).plus (constant (1000000*a))
  | .short => (Coeff.marked (-(3000000*a : ℤ))).plus (constant (65000*a))
  | .long => (Coeff.marked (-(3000000*a : ℤ))).plus (constant (130000*a))
  | .delayAt i =>
    (position i (3000000*a)).plus <|
      (Coeff.marked (-(36000000*a : ℤ))).plus <|
      (flip (markedLabel q) n (-(36000000*a : ℤ))).plus <|
      constant (-(30000*a*(70*i+(if q = 3 then 341 else 362)) : ℤ))
  | .tailAt j =>
    match reference j with
    | none => {}
    | some (t,_) =>
      (excess t.label t.column (3000000*a)).plus (constant (-(3*a*t.p : ℤ)))

def compileAll (q n : ℕ) : List (ℕ × Atom) → Coeff
  | [] => {}
  | (a,t)::ts => (t.compile q n a).plus (compileAll q n ts)

def makeRow (d : Prefix.Masks) (q h : ℕ) (b : Coeff) : Row d.length where
  pred i := univ.filter (fun j => (d[i.val]).testBit j.val = true)
  first := begins
  q := univ.filter (fun i => i.val+1 = markedLabel q)
  horizon := h
  z := b.z
  mark := b.mark
  rank i := b.weight (i.val+1)
  tail i j := b.tail (i.val+1) j.val
  inv i j := b.inv (i.val+1) (j.val+1)

def Packet.row (c : Packet) :=
  makeRow c.d c.q c.h (compileAll c.q c.d.length c.weights)

theorem Packet.fits (c : Packet) : Fits c.d ⟨c.q,c.h,Prefix.path c.d⟩ c.row := by
  constructor
  · intro i j
    simp [row,makeRow]
  · exact fun _ h => h
  · rfl

variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
    {idx : P → ℕ} {d : Prefix.Masks} {q h : ℕ}

def places (idx : P → ℕ) (x : P) (f : Ranks P) (i : ℕ) := rank (named idx x i) f
def afterOutside (idx : P → ℕ) (x : P) (n q : ℕ) (f : Ranks P) : Prop :=
  ∃ i : Fin n, i.val+1 = markedLabel q ∧ ∃ v, n < idx v ∧ f v < f (named idx x (i.val+1))

theorem compile_value (c : Packet) (a : Early x y z idx) (hd : Realizes idx c.d)
    (f : Ranks P) :
    (layout a hd c.fits).cost (Layout.reversed f) =
      value c.d.length c.h (places idx x f) (afterOutside idx x c.d.length c.q f)
        (compileAll c.q c.d.length c.weights) := by
  let L := layout a hd c.fits
  have eq : L.dropped f ↔ afterOutside idx x c.d.length c.q f := by
    unfold Layout.dropped afterOutside
    simp only [L,layout,Packet.row,makeRow,mem_filter,mem_univ,true_and]
  rw [Layout.formula]
  change _ + (if L.dropped f then _ else _) = _
  have lt (u v : P) : f u < f v ↔ rank u f < rank v f := by simp only [rank,Fin.lt_def,Nat.add_lt_add_iff_right]
  unfold value
  by_cases drop : L.dropped f
  · rw [ite_eq_left drop,ite_eq_left (eq.mp drop)]
    simp only [Layout.placeCharge,sum_add_distrib,Packet.row,makeRow,layout,places,lt]
    ac_rfl
  · rw [ite_eq_right drop,ite_eq_right (mt eq.mpr drop)]
    simp only [Layout.placeCharge,sum_add_distrib,Packet.row,makeRow,layout,places,lt]
    ac_rfl

end
end Aigner.Runs.Scores
