module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.BandLevel

@[expose] public section

/-! Read a corridor word as a pair of integer boundary functions. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

open Step

def tally (f : Step → ℕ) (w : List Step) (k : ℕ) := ((w.take k).map f).sum

@[simp] theorem tally_zero (f w) : tally f w 0 = 0 := rfl

@[simp] theorem tally_cons (f w s i) : tally f (s::w) (i+1) = f s + tally f w i := by
  simp [tally]

theorem tally_succ (f : Step → ℕ) {w : List Step} {k : ℕ} (hk : k < w.length) :
    tally f w (k+1) = tally f w k + f w[k] := by
  induction w generalizing k with
  | nil => simp at hk
  | cons s w ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h : k < w.length := by simpa using hk
      simp only [tally_cons,List.getElem_cons_succ,ih h]
      rw [add_assoc]

theorem tally_le (w : List Step) : tally Step.left w w.length ≤ w.length := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.length_cons,tally_cons]
    have : s.left ≤ 1 := by cases s <;> decide
    omega

theorem Corridor.tally_level {w n} (c : Corridor n w) {k : ℕ} (h : k ≤ w.length) :
    (k = w.length → tally Step.left w k + 1 = n + tally Step.right w k) ∧
    (k < w.length → tally Step.left w k + 2 ≤ n + tally Step.right w k) := by
  induction w generalizing n k with
  | nil =>
    have a : n=1 := c
    simp at h
    simp [h,a]
  | cons s w ih =>
    rw [Corridor] at c
    have b : s.left ≤ 1 := by cases s <;> decide
    rw [List.length_cons] at h ⊢
    cases k with
    | zero =>
      simp only [tally_zero];omega
    | succ k =>
      have := ih c.2 (k:=k) (by omega)
      simp only [tally_cons];omega

theorem tally_band {w} (c : Corridor 2 w) {k : ℕ} (h : k ≤ (U::w).length) :
    (k = (U::w).length → tally Step.left (U::w) k = tally Step.right (U::w) k) ∧
    tally Step.left (U::w) k ≤ tally Step.right (U::w) k ∧
    (0 < k → k < (U::w).length → tally Step.left (U::w) k < tally Step.right (U::w) k) := by
  cases k with
  | zero => simp
  | succ k =>
    have := c.tally_level (k:=k) (by simpa using h)
    simp only [tally_cons,List.length_cons,Step.left,Step.right] at h ⊢
    omega

def asBand {w} (c : Corridor 2 w) : Band where
  a := tally Step.left (U::w) (U::w).length
  b := (U::w).length - tally Step.left (U::w) (U::w).length
  lo := tally Step.left (U::w)
  hi := tally Step.right (U::w)
  start := by simp
  finish := by
    rw [Nat.add_sub_of_le (tally_le _)]
    exact ⟨rfl,((tally_band c le_rfl).1 rfl).symm⟩
  valid := by
    intro k hk
    rw [Nat.add_sub_of_le (tally_le _)] at hk
    exact (tally_band c hk).2.1
  step := by
    intro k hk
    rw [Nat.add_sub_of_le (tally_le _)] at hk
    rw [tally_succ _ hk,tally_succ _ hk]
    cases (U::w)[k] <;> simp [Step.left,Step.right]

theorem band_size {w} (c : Corridor 2 w) :
    (asBand c).a+(asBand c).b = (U::w).length := Nat.add_sub_of_le (tally_le _)

theorem band_indecomp {w} (c : Corridor 2 w) : Indecomp (Band.Person (asBand c)) := by
  apply Band.indecomposable
  intro k p h
  rw [band_size] at h
  exact (tally_band c h.le).2.2 p h

theorem step_recover {w} (c : Corridor 2 w) {k : ℕ} (h : k < (U::w).length) :
    stepR (asBand c).team k = (U::w)[k] := by
  have hk : k+1 ≤ (asBand c).a+(asBand c).b := by rw [band_size];exact h
  have p := (asBand c).endpoints (k:=k) (by omega)
  have q := (asBand c).endpoints hk
  rw [stepR,p.1,p.2,q.1,q.2]
  change (if tally Step.left (U::w) k < tally Step.left (U::w) (k+1) then
    if tally Step.right (U::w) k < tally Step.right (U::w) (k+1) then R else D
    else if tally Step.right (U::w) k < tally Step.right (U::w) (k+1) then U else L) = _
  rw [tally_succ _ h,tally_succ _ h]
  cases (U::w)[k] <;> simp [Step.left,Step.right]

theorem wordR_at {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    (A : Finset α) (k n : ℕ) {i : ℕ} (h : i < (wordR A k n).length) :
    (wordR A k n)[i] = stepR A (k+i) := by
  induction n generalizing k i with
  | zero => simp at h
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hl : i < (wordR A (k+1) n).length := by simpa [wordR] using h
      simpa [wordR,show k+1+i=k+i.succ by omega] using ih (k+1) hl

theorem band_encode {w} (c : Corridor 2 w) : encode (asBand c).team = U::w := by
  unfold encode
  apply List.ext_getElem (by rw [wordR_len,Band.card_people,band_size])
  intro i hi hl
  rw [wordR_at _ _ _ hi,Nat.zero_add]
  exact step_recover c hl

end
end Balance
