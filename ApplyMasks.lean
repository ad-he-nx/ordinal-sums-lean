module

public import ApplyEight
public import PreprintProofs.Aigner.Tree
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Connect the masks in the supplied search tree to the strict
predecessor relation. Bits are numbered from zero, labels from one. -/
namespace Aigner.Runs
open Finset Prefix
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

def Shows (idx : P → ℕ) (u : P) (m : ℕ) :=
  ∀ j, m.testBit j = true ↔ ∃ v, idx v = j+1 ∧ v < u

def Realizes (idx : P → ℕ) (d : Masks) :=
  ∀ i m, d[i]? = some m → ∃ u, idx u = i+1 ∧ Shows idx u m

omit [PartialOrder P] [Fintype P] in
lemma positions (idx : P → ℕ) (S : Finset P) :
    ∃ m : ℕ, ∀ j, m.testBit j = true ↔ ∃ u ∈ S, idx u = j+1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,fun j => by simp⟩
  | @insert a S _ ih =>
    obtain ⟨m,h⟩ := ih
    by_cases q : idx a = 0
    · exact ⟨m,fun j => by rw [h]; simp [q]⟩
    refine ⟨2^(idx a-1) ||| m,fun j => ?_⟩
    rw [Nat.testBit_or,Bool.or_eq_true,h,Nat.testBit_two_pow,decide_eq_true_iff]
    simp only [exists_mem_insert]
    exact or_congr (by omega) Iff.rfl

lemma Early.mask (a : Early x y z idx) (u : P) :
    ∃ m, Shows idx u m ∧ m < 2^(idx u-1) := by
  obtain ⟨m,h⟩ := positions idx (univ.filter fun v => v < u)
  have f : Shows idx u m := by
    intro j
    rw [h]
    simp only [mem_filter,mem_univ,true_and]
    exact exists_congr fun _ => and_comm
  have eq : m % 2^(idx u-1) = m := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases lt : j < idx u-1
    · simp [lt]
    have no : m.testBit j = false := by
      apply Bool.eq_false_iff.mpr
      intro g
      obtain ⟨v,e,k⟩ := (f j).mp g
      have := a.order _ _ k
      omega
    simp [no]
  exact ⟨m,f,eq ▸ Nat.mod_lt m (by positivity : 0 < 2^(idx u-1))⟩

lemma Early.has_bit (a : Early x y z idx) {u v : P} {m : ℕ} (h : Shows idx u m) :
    m.testBit (idx v-1) = true ↔ v < u := by
  have v1 := a.pos v
  rw [h,Nat.sub_add_cancel v1]
  exact ⟨fun ⟨_,q,g⟩ => a.inj q ▸ g,fun l => ⟨v,rfl,l⟩⟩

omit [Fintype P] in
lemma Shows.sub {u v : P} {m n : ℕ} (s : Shows idx u m) (t : Shows idx v n) (lt : u < v) :
    m &&& n = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases q : m.testBit i with
  | false => rfl
  | true =>
    obtain ⟨w,e,g⟩ := (s i).mp q
    rw [(t i).mpr ⟨w,e,g.trans lt⟩]
    rfl

lemma Early.closed (a : Early x y z idx) {u : P} {m : ℕ} (s : Shows idx u m)
    (d : Masks) (j : ℕ)
    (get : ∀ i n, d[i]? = some n → ∃ v, idx v = j+i+1 ∧ Shows idx v n) :
    closedFrom m j d = true := by
  induction d generalizing j with
  | nil => rfl
  | cons n d ih =>
    obtain ⟨v,e,g⟩ := get 0 n rfl
    rw [closedFrom,Bool.and_eq_true]
    constructor
    · cases h : m.testBit j with
      | false => rfl
      | true =>
        have l : v < u := (a.has_bit s).mp (by rwa [e,show j+0+1-1=j by omega])
        simp [g.sub s l]
    · apply ih
      intro i k hi
      obtain ⟨w,t,r⟩ := get (i+1) k hi
      exact ⟨w,by omega,r⟩

omit [Fintype P] in
lemma Realizes.next {d : Masks} (h : Realizes idx d) {m : ℕ} {u : P}
    (hu : idx u = d.length+1) (s : Shows idx u m) : Realizes idx (d++[m]) := by
  intro i n hi
  rw [List.getElem?_append] at hi
  split at hi
  · exact h i n hi
  next p =>
    obtain ⟨lt,he⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [List.length_singleton] at lt
    have e : i = d.length := by omega
    subst i
    clear he
    simp at hi
    subst n
    exact ⟨u,hu,s⟩

end Aigner.Runs
