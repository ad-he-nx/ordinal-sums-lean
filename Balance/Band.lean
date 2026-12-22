module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Steps
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-! Two monotone boundaries define a genuine finite poset.  The order
is the intersection of the implications y present ⇒ x present over all
points in the band. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

structure Band where
  a : ℕ
  b : ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  start : lo 0 = 0 ∧ hi 0 = 0
  finish : lo (a+b) = a ∧ hi (a+b) = a
  valid : ∀ k, k ≤ a+b → lo k ≤ hi k
  step : ∀ k, k < a+b → lo k ≤ lo (k+1) ∧ lo (k+1) ≤ lo k+1 ∧
    hi k ≤ hi (k+1) ∧ hi (k+1) ≤ hi k+1

namespace Band
variable (B : Band)

inductive Person (B : Band)
  | left (i : Fin B.a)
  | right (j : Fin B.b)
deriving DecidableEq

open Person

def equiv : Person B ≃ (Fin B.a ⊕ Fin B.b) where
  toFun
    | .left i => .inl i
    | .right j => .inr j
  invFun
    | .inl i => .left i
    | .inr j => .right j
  left_inv := by intro p;cases p <;> rfl
  right_inv := by intro p;cases p <;> rfl

instance : Fintype (Person B) := Fintype.ofEquiv _ B.equiv.symm

@[simp] theorem card_people : Fintype.card (Person B) = B.a+B.b := by
  rw [Fintype.card_congr B.equiv,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

def Valid (k r : ℕ) : Prop := k ≤ B.a+B.b ∧ B.lo k ≤ r ∧ r ≤ B.hi k

theorem slope {i j : ℕ} (ij : i ≤ j) (e : j ≤ B.a+B.b) :
    B.lo i ≤ B.lo j ∧ B.lo j + i ≤ B.lo i + j ∧
    B.hi i ≤ B.hi j ∧ B.hi j + i ≤ B.hi i + j := by
  induction j, ij using Nat.le_induction with
  | base => omega
  | succ j le ih =>
    have := ih (by omega)
    have := B.step _ e
    omega

theorem limits {k r : ℕ} (v : B.Valid k r) :
    r ≤ k ∧ r ≤ B.a ∧ k-r ≤ B.b := by
  have p := B.slope (Nat.zero_le _) v.1
  have q := B.slope v.1 le_rfl
  have := B.start
  have := B.finish
  unfold Valid at v
  omega

theorem lower {k : ℕ} (h : k ≤ B.a+B.b) : B.Valid k (B.lo k) :=
  ⟨h,le_rfl,B.valid _ h⟩
theorem upper {k : ℕ} (h : k ≤ B.a+B.b) : B.Valid k (B.hi k) :=
  ⟨h,B.valid _ h,le_rfl⟩

def present (k r : ℕ) : Person B → Prop
  | .left i => i.val < r
  | .right j => j.val < k-r

def prior (x y : Person B) : Prop :=
  ∀ k r, B.Valid k r → B.present k r y → B.present k r x

theorem reaches {f : ℕ → ℕ} {n m : ℕ} (z : f 0=0) (endp : m ≤ f n)
    (s : ∀ i, i < n → f (i+1) ≤ f i+1) : ∃ i, i ≤ n ∧ f i=m := by
  induction n with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ n ih =>
    by_cases c : m ≤ f n
    · obtain ⟨i,p,q⟩ := ih c (by intro i le;apply s;omega)
      exact ⟨i,by omega,q⟩
    have a := s n (by omega)
    exact ⟨n+1,le_rfl,by omega⟩

theorem ll (i j : Fin B.a) : B.prior (left i) (left j) ↔ i ≤ j := by
  constructor
  · intro h
    obtain ⟨k,hk,p⟩ := reaches (n:=B.a+B.b) (m:=j.val+1) B.start.1
      (by rw [B.finish.1];exact j.isLt) (fun k h => (B.step k h).2.1)
    have := h k _ (B.lower hk) (by rw [present,p];omega)
    rw [present,p] at this
    omega
  intro ij k r _ hj
  rw [present] at *
  omega

theorem rr (i j : Fin B.b) : B.prior (right i) (right j) ↔ i ≤ j := by
  constructor
  · intro h
    obtain ⟨k,hk,p⟩ := reaches (f:=fun k => k-B.lo k) (n:=B.a+B.b)
      (m:=j.val+1) (by simp) (by simp [B.finish.1])
      (by intro k hk;have := B.step k hk;omega)
    have := h k _ (B.lower hk) (by rw [present];omega)
    rw [present] at this
    omega
  intro ij k r _ hj
  rw [present] at *
  omega

theorem separate (i : Fin B.a) (j : Fin B.b) :
    ¬(B.prior (left i) (right j) ∧ B.prior (right j) (left i)) := by
  rintro ⟨a,b⟩
  have hk : i.val+j.val+1 ≤ B.a+B.b := by omega
  have c := a _ _ (B.lower hk)
  have d := b _ _ (B.lower hk)
  simp only [present] at c d
  omega

instance : PartialOrder (Person B) where
  le := B.prior
  le_refl := by intro x k r _ h;exact h
  le_trans := by intro x y z xy yz k r v h;exact xy k r v (yz k r v h)
  le_antisymm := by
    intro x y xy yx
    cases x with
    | left i =>
      cases y with
      | left j => exact congrArg left (le_antisymm ((B.ll i j).mp xy) ((B.ll j i).mp yx))
      | right j => exact False.elim (B.separate i j ⟨xy,yx⟩)
    | right j =>
      cases y with
      | left i => exact False.elim (B.separate i j ⟨yx,xy⟩)
      | right i => exact congrArg right (le_antisymm ((B.rr j i).mp xy) ((B.rr i j).mp yx))

def team : Finset (Person B) := univ.image left

@[simp] theorem is_left (i : Fin B.a) : left i ∈ B.team := by simp [team]
@[simp] theorem not_left (j : Fin B.b) : right j ∉ B.team := by simp [team]

theorem chains : Two B.team := by
  constructor
  · intro x y hx hy
    cases x <;> cases y <;> simp at hx hy
    exact or_iff_not_imp_left.mpr (fun n => (B.ll _ _).mpr
      (le_of_not_ge (fun a => n ((B.ll _ _).mpr a))))
  intro x y hx hy
  cases x <;> cases y <;> simp at hx hy
  exact or_iff_not_imp_left.mpr (fun n => (B.rr _ _).mpr
    (le_of_not_ge (fun a => n ((B.rr _ _).mpr a))))

end Band
end
end Balance
