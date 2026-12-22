module

public import ApplyExpected

@[expose] public section

/-! A sparse certificate format for all terms of a supplied score.
Labels in the certificate are one-based. A tail index refers to the
joint list of checked tests and their witnesses, starting at index zero. -/
namespace Aigner.Runs.Scores
open Prefix Observations Tails
open scoped Classical

inductive Atom
  | cap (i b : ℕ) (links : List ℕ)
  | inv (i j : ℕ)
  | rev12
  | rev23
  | short
  | long
  | delayAt (i : ℕ)
  | tailAt (r : ℕ)

structure Packet where
  d : Masks
  q : ℕ
  h : ℕ
  weights : List (ℕ × Atom)

def reference (r : ℕ) := (tests.zip witnesses)[r]?

def Atom.verify (d : Masks) (q h : ℕ) : Atom → Bool
  | .cap i b links => decide (1 ≤ i ∧ i ≤ d.length ∧ derive d (i-1) links = some b)
  | .inv i j => decide (1 ≤ i ∧ i < j ∧ j ≤ d.length)
  | .rev12 | .rev23 => true
  | .short => q == 2
  | .long => q == 4
  | .delayAt i => decide ((q = 3 ∨ q = 5) ∧ 7 ≤ i ∧ i ≤ d.length)
  | .tailAt r =>
    match reference r with
    | none => false
    | some (t,w) => decide (w.d = d ∧ w.horizon = h ∧ 1 ≤ t.label ∧ t.label ≤ d.length)

def Packet.verify (c : Packet) :=
  c.weights.all fun p => decide (0 < p.1) && p.2.verify c.d c.q c.h

variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
  {idx : P → ℕ} {d : Masks} {q h : ℕ}
noncomputable section

def named (idx : P → ℕ) (x : P) (i : ℕ) := if H : ∃ v, idx v = i then H.choose else x

lemma name_eq (x : P) (hd : Realizes idx d) {i : ℕ} (lo : 1 ≤ i) (hi : i ≤ d.length) :
    idx (named idx x i) = i := by
  have b : i-1 < d.length := by omega
  obtain ⟨v,hv,_⟩ := hd _ _ (List.getElem?_eq_getElem b)
  have ex : ∃ v, idx v = i := ⟨v,by omega⟩
  rw [named,dite_eq_left ex]
  exact ex.choose_spec

def Atom.eval (x y z : P) (idx : P → ℕ) (n q : ℕ) : Atom → Ranks P → ℚ
  | .cap i b _ => fun f => place (named idx x i) f - (b:ℚ)/1000
  | .inv i j => fun f => crosses (named idx x i) (named idx x j) f - 1/3
  | .rev12 => fun f => 1/3 - crosses x y f
  | .rev23 => fun f => 1/3 - crosses y z f
  | .short => fun f => 65/3000 - late idx n y f
  | .long => fun f => 130/3000 - late idx n z f
  | .delayAt i => if q = 3 then delay idx n (named idx x i) (named idx x n) y (341/100)
      else delay idx n (named idx x i) (named idx x n) z (362/100)
  | .tailAt r =>
    match reference r with
    | none => fun _ => 0
    | some (t,w) => fun f =>
      event (fun g => rank (named idx x t.label) g > w.horizon+1+t.column) f - (t.p:ℚ)/1000000

theorem Atom.weighted (x y z : P) (hd : Realizes idx d)
    {t : Atom} (ck : t.verify d q h) : Weighted x y z idx d q (t.eval x y z idx d.length q) := by
  cases t with
  | cap i b links =>
    obtain ⟨lo,hi,der⟩ := of_decide_eq_true ck
    exact .bound _ (i-1) b links ((name_eq x hd lo hi).trans (by omega)) der
  | inv i j =>
    obtain ⟨lo,lt,hi⟩ := of_decide_eq_true ck
    exact .invert (named idx x i) (named idx x j) (by
      rw [name_eq x hd lo (by omega), name_eq x hd (by omega) hi]; exact lt)
  | rev12 => exact .reverse₁
  | rev23 => exact .reverse₂
  | short => exact .two (beq_iff_eq.mp ck)
  | long => exact .four (beq_iff_eq.mp ck)
  | delayAt i =>
    obtain ⟨cond,lo,hi⟩ := of_decide_eq_true ck
    have e := name_eq x hd (show 1 ≤ i by omega) hi
    have l := name_eq x hd (show 1 ≤ d.length by omega) le_rfl
    rcases cond with rfl|rfl
    · exact .three _ _ rfl (by omega) (by omega) l
    · exact .five _ _ rfl (by omega) (by omega) l
  | tailAt r =>
    cases a : reference r with
    | none => simp [verify,a] at ck
    | some p =>
      obtain ⟨t,w⟩ := p
      simp only [verify,a,decide_eq_true_eq] at ck
      rw [eval,a]
      exact .tail (named idx x t.label) t w (List.mem_of_getElem? a)
        ck.1 (name_eq x hd ck.2.2.1 ck.2.2.2)

def combine (x y z : P) (idx : P → ℕ) (n q : ℕ) :
    List (ℕ × Atom) → Ranks P → ℚ
  | [], _ => 0
  | (a,t)::ts, f => a * t.eval x y z idx n q f + combine x y z idx n q ts f

theorem Packet.weighted (x y z : P) {c : Packet} (hd : Realizes idx c.d)
    (ck : c.verify) :
    Weighted x y z idx c.d c.q (combine x y z idx c.d.length c.q c.weights) := by
  obtain ⟨d,q,h,ts⟩ := c
  simp only [verify] at ck
  induction ts with
  | nil => exact .zero
  | cons p ts ih =>
    obtain ⟨a,t⟩ := p
    simp only [List.all_cons,Bool.and_eq_true] at ck
    exact .add (.scale a (Atom.weighted x y z hd ck.1.2)) (ih hd ck.2)

end
end Aigner.Runs.Scores
