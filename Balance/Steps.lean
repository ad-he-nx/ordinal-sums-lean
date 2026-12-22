module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Ranks
public import Balance.Lower

@[expose] public section

/-! Encoding the two boundary paths; no choice of a particular linear
extension is needed to determine the word of a chain decomposition. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

open Step

def stepR (A : Finset α) (k : ℕ) : Step :=
  if loR A k < loR A (k+1) then
    if hiR A k < hiR A (k+1) then R else D
  else if hiR A k < hiR A (k+1) then U else L

def wordR (A : Finset α) : ℕ → ℕ → List Step
  | _, 0 => []
  | k, n+1 => stepR A k :: wordR A (k+1) n

def encode (A : Finset α) := wordR A 0 (Fintype.card α)

theorem ends_eq (A : Finset α) {k : ℕ} (h : k < Fintype.card α) :
    loR A (k+1) = loR A k + (stepR A k).left ∧
    hiR A (k+1) = hiR A k + (stepR A k).right := by
  have := ends_step A h
  unfold stepR
  split_ifs <;> simp only [Step.left,Step.right] <;> omega

theorem span_step (A : Finset α) {k : ℕ} (h : k < Fintype.card α) :
    spanR A (k+1) = spanR A k + (stepR A k).right - (stepR A k).left := by
  have := ends_eq A h
  have := interval_ok A h.le
  unfold spanR
  omega

theorem span_dual (A : Finset α) {k : ℕ} (h : k < Fintype.card α) :
    spanR A k = spanR A (k+1) + (stepR A k).dual.right - (stepR A k).dual.left := by
  have e := span_step A h
  have p : 0 < spanR A k := by unfold spanR;have := interval_ok A h.le;omega
  generalize stepR A k=s at *
  cases s <;> simp only [Step.dual,Step.left,Step.right] at * <;> omega

@[simp] theorem span_start (A : Finset α) : spanR A 0 = 1 := by
  simp [spanR,(at_empty A).1,(at_empty A).2]

@[simp] theorem span_end (A : Finset α) : spanR A (Fintype.card α) = 1 := by
  rw [spanR,(at_all A).1,(at_all A).2]
  omega

@[simp] theorem wordR_len (A : Finset α) (k n : ℕ) : (wordR A k n).length = n := by
  induction n generalizing k <;> simp_all [wordR]

theorem wordR_append (A : Finset α) (k m n : ℕ) :
    wordR A k (m+n) = wordR A k m ++ wordR A (k+m) n := by
  induction m generalizing k with
  | zero => simp [wordR]
  | succ m ih =>
    rw [Nat.succ_add,wordR,wordR,ih,List.cons_append,show k+1+m=k+m.succ by omega]

theorem wordR_split (A : Finset α) {u v} (h : encode A=u++v) :
    u.length + v.length = Fintype.card α ∧
    wordR A 0 u.length=u ∧ wordR A u.length v.length=v := by
  have len := congrArg List.length h
  simp only [encode,wordR_len,List.length_append] at len
  refine ⟨len.symm,?_⟩
  unfold encode at h
  rw [len,wordR_append,Nat.zero_add] at h
  have e := congrArg (List.take u.length) h
  rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),List.take_left] at e
  rw [e] at h
  exact ⟨e,List.append_cancel_left h⟩

theorem Two.corridor {A : Finset α} (ch : Two A) (ind : Indecomp α)
    (k n : ℕ) (p : 0 < k) (e : k+n=Fintype.card α) :
    Corridor (spanR A k) (wordR A k n) := by
  induction n generalizing k with
  | zero =>
    rw [wordR,Corridor,show k=Fintype.card α by omega,span_end]
  | succ n ih =>
    rw [wordR,Corridor,←span_step _ (by omega)]
    exact ⟨ch.thick ind p (by omega),ih _ (by omega) (by omega)⟩

theorem Two.corridor_word {A : Finset α} (ch : Two A) (ind : Indecomp α)
    (size : 2 ≤ Fintype.card α) :
    ∃ w, encode A=U::w ∧ w.length+1=Fintype.card α ∧ Corridor 2 w := by
  let m := Fintype.card α - 1
  have sz : Fintype.card α=m+1 := by unfold m;omega
  have pos := ch.thick ind (k:=1) (by decide) size
  have e := span_step A (k:=0) (by omega)
  rw [span_start] at e
  have u : stepR A 0 = U ∧ spanR A 1=2 := by
    generalize stepR A 0=s at *
    cases s <;> simp [Step.left,Step.right] at e ⊢ <;> omega
  have c := ch.corridor ind 1 m (by decide) (by omega)
  rw [u.2] at c
  refine ⟨_,?_,by rw [wordR_len,sz],c⟩
  rw [encode,sz,wordR,u.1]

theorem Two.cut {A : Finset α} (ch : Two A) (ind : Indecomp α)
    (size : 2 ≤ Fintype.card α) (ne : Fintype.card α ≠ 3) : HasCut (encode A) [1] := by
  obtain ⟨w,e,h,c⟩ := ch.corridor_word ind size
  rw [e]
  apply main_lower c <;> rintro rfl <;> simp at h <;> omega

end
end Balance
