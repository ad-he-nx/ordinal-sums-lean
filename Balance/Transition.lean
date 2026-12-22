module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Counts

@[expose] public section

/-! The transfer on each adjacent pair of levels is exact, both in the
forward direction and when reading the chain decomposition backwards. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

theorem Two.pre_count {A T : Finset α} {k i : ℕ} (ch : Two A) (t : T ∈ levels (k+1))
    (r : rnk A T = loR A k + i) :
    E T = ∑ S ∈ duo A k i, E S := by
  obtain ⟨ct,dt⟩ := mem_levels.mp t
  have spec : ∀ S, S ∈ duo A k i ↔ ∅ ⊆ S ∧ S ⊆ T ∧ S.card=k ∧ Down S := by
    intro S
    rw [mem_duo,←r]
    constructor
    · rintro ⟨s,a⟩
      exact ⟨empty_subset _,(ch.neighbours s t).mpr a,mem_levels.mp s⟩
    · rintro ⟨-,st,cs,ds⟩
      have s := mem_levels.mpr ⟨cs,ds⟩
      exact ⟨s,(ch.neighbours s t).mp st⟩
  have e := E_layer k (empty_subset T) empty_down dt (by simp) (by omega) _ spec
  simp only [sdiff_empty] at e
  rw [e]
  refine sum_congr rfl ?_
  intro S s
  obtain ⟨-,st,cs,-⟩ := (spec S).mp s
  have one : (T \ S).card=1 := by rw [card_sdiff_of_subset st];omega
  rw [ext_one one,mul_one]

theorem Two.post_count {A S : Finset α} {k i : ℕ} (ch : Two A) (s : S ∈ levels k)
    (hk : k < Fintype.card α) (r : rnk A S + 1 = loR A (k+1) + i) :
    E (univ \ S) = ∑ T ∈ duo A (k+1) i, E (univ \ T) := by
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  have spec : ∀ T, T ∈ duo A (k+1) i ↔ S ⊆ T ∧ T ⊆ univ ∧ T.card=k+1 ∧ Down T := by
    intro T
    rw [mem_duo,←r]
    constructor
    · rintro ⟨t,a⟩
      exact ⟨(ch.neighbours s t).mpr (by omega),subset_univ _,mem_levels.mp t⟩
    · rintro ⟨st,-,ct,dt⟩
      have t := mem_levels.mpr ⟨ct,dt⟩
      have := (ch.neighbours s t).mp st
      exact ⟨t,by omega⟩
  rw [E_layer (k+1) (subset_univ S) ds all_down (by omega) (by rw [card_univ];exact hk) _ spec]
  refine sum_congr rfl ?_
  intro T t
  obtain ⟨st,-,ct,-⟩ := (spec T).mp t
  have one : (T \ S).card=1 := by rw [card_sdiff_of_subset st];omega
  rw [ext_one one,one_mul]

theorem Two.FR_succ {A : Finset α} (ch : Two A) {k : ℕ} (hk : k < Fintype.card α) :
    FR A (k+1) = push (stepR A k) (FR A k) := by
  have len : (FR A (k+1)).length = (push (stepR A k) (FR A k)).length := by
    rw [len_push,FR_len,FR_len,span_step A hk]
  apply row_ext len
  intro i h
  have h' := h
  rw [len] at h'
  rw [FR_len] at h
  obtain ⟨t,r⟩ := ch.cell_at (k:=k+1) hk h
  rw [FR,FR, rowR_at _ _ _ h, ←ch.sum_duo hk.le E (stepR A k) i h']
  exact ch.pre_count t (by rw [r,(ends_eq A hk).1];omega)

theorem Two.GR_pred {A : Finset α} (ch : Two A) {k : ℕ} (hk : k < Fintype.card α) :
    GR A k = push (stepR A k).dual (GR A (k+1)) := by
  have len : (GR A k).length = (push (stepR A k).dual (GR A (k+1))).length := by
    rw [len_push,GR_len,GR_len,←span_dual A hk]
  apply row_ext len
  intro i h
  have h' := h
  rw [len] at h'
  rw [GR_len] at h
  obtain ⟨s,r⟩ := ch.cell_at hk.le h
  rw [GR,GR, rowR_at _ _ _ h, ←ch.sum_duo (k:=k+1) hk
      (fun T => E (univ \ T)) (stepR A k).dual i h']
  apply ch.post_count s hk
  rw [r,(ends_eq A hk).1]
  cases stepR A k <;> simp only [Step.left,Step.dual] <;> omega

theorem Two.FR_start {A : Finset α} (ch : Two A) : FR A 0=[1] := by
  obtain ⟨c,-⟩ := ch.cell_at (Nat.zero_le (Fintype.card α)) (i:=0) (by simp)
  have e := card_eq_zero.mp (mem_levels.mp c).1
  rw [Nat.add_zero] at e
  simp [FR,rowR,e]

theorem Two.GR_end {A : Finset α} (ch : Two A) : GR A (Fintype.card α)=[1] := by
  obtain ⟨c,-⟩ := ch.cell_at (le_refl (Fintype.card α)) (i:=0) (by simp)
  have e := eq_univ_of_card _ (mem_levels.mp c).1
  rw [Nat.add_zero] at e
  simp [GR,rowR,e]

theorem Two.forward_word {A : Finset α} (ch : Two A) {k n : ℕ} (hk : k+n ≤ Fintype.card α) :
    forward (wordR A k n) (FR A k) = FR A (k+n) := by
  induction n generalizing k with
  | zero => simp [wordR]
  | succ n ih =>
    rw [wordR,fwd_cons,←ch.FR_succ (by omega),ih (by omega),
        show k+1+n=k+n.succ by omega]

theorem Two.backward_word {A : Finset α} (ch : Two A) {k n : ℕ} (hk : k+n ≤ Fintype.card α) :
    backward (wordR A k n) (GR A (k+n)) = GR A k := by
  induction n generalizing k with
  | zero => simp [wordR]
  | succ n ih =>
    rw [wordR,back_cons,show k+n.succ=k+1+n by omega,ih (by omega),←ch.GR_pred (by omega)]

theorem Two.rows_split {A : Finset α} (ch : Two A) {u v} (h : encode A=u++v) :
    u.length ≤ Fintype.card α ∧ forward u [1] = FR A u.length ∧ backward v [1] = GR A u.length := by
  obtain ⟨size,e1,e2⟩ := wordR_split A h
  have f := ch.forward_word (k:=0) (n:=u.length) (by omega)
  have g := ch.backward_word size.le
  rw [e1,ch.FR_start,Nat.zero_add] at f
  rw [e2,size,ch.GR_end] at g
  exact ⟨by omega,f,g⟩

end
end Balance
