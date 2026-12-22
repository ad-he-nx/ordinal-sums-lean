module

public import PreprintProofs.Aigner.Observations

@[expose] public section

/-! Soundness of pruning. Once the lower-bound test succeeds on the
ideals above the next observation, the total at the full set can
never decrease. This proves the unbounded continuation step in §6
with weak inequalities on the proper ideals. -/
namespace Aigner.Observations
open Finset
open scoped Classical
variable {n : ℕ}

def credit (l : ℤ) (x : Batch) := x.2 + x.1*l

def OK (l : ℤ) (x : Batch) := 0 ≤ x.1 ∧ 0 ≤ credit l x

lemma OK.shifted {x : Batch} {l c t : ℤ} (h : OK l x) (le : l ≤ c+t) :
    OK t (shift c x) := by
  refine ⟨h.1,h.2.trans ?_⟩
  have e : credit t (shift c x) = credit (c+t) x := by unfold credit shift; dsimp; ring
  rw [e]
  exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left le h.1) _

lemma OK.add_left {x y : Batch} {t : ℤ} (h : OK t x) (g : OK t y) :
    OK t ((numbers n).pair x y) ∧ credit t y ≤ credit t ((numbers n).pair x y) := by
  have e : credit t ((numbers n).pair x y) = credit t x + credit t y := by
    unfold credit numbers
    dsimp
    ring
  refine ⟨⟨Int.add_nonneg h.1 g.1,?_⟩,?_⟩
  · rw [e]
    exact Int.add_nonneg h.2 g.2
  · rw [e]
    exact Int.le_add_of_nonneg_left h.2

/-- Only the lower-bound direction of the minimum recurrence is needed. -/
structure Lower (s : Row n) (k : ℕ) (L : Table n ℤ) : Prop where
  full : L univ = 0
  next : ∀ U, s.ideal U → ∀ i ∈ s.last U,
    L (U.erase i) ≤ s.charge (k+1) U i + L U

def Ready (s : Row n) (g : State n) (L : Table n ℤ) (B : Table n Batch) :=
  ∀ U, s.ideal U → g ⊆ U → OK (L U) (B U)

lemma Row.full (s : Row n) : s.ideal univ := fun i _ => subset_univ (s.pred i)

lemma Row.previous {s : Row n} {U : State n} {i : Fin n} (h : i ∈ s.last U) :
    s.ideal (U.erase i) :=
  (mem_filter.mp (mem_toList.mp h)).2

lemma Lower.fill_ok {s : Row n} {k l : ℕ} {L : Table n ℤ} {B : Table n Batch} {g : State n}
    (h : Lower s k L) (le : k+1 ≤ l) (a : Ready s g L B) (d : ℕ)
    (U : State n) (hu : s.ideal U) :
    OK (L U) (s.fill (numbers n) l g B d U) ∧ (0 < d → g ⊆ U →
      credit (L U) (B U) ≤ credit (L U) (s.fill (numbers n) l g B d U)) := by
  have zero : OK (L U) ((numbers n).empty) := by simp [OK,numbers,credit]
  induction d generalizing U with
  | zero =>
    rw [Row.fill]
    exact ⟨zero,fun hi => by omega⟩
  | succ d ih =>
    rw [Row.fill]
    by_cases sub : g ⊆ U
    · rw [ite_eq_left sub]
      suffices ∀ xs : List (Fin n), (∀ i ∈ xs, i ∈ s.last U) →
          let R := xs.foldr (fun i y => (numbers n).pair
            ((numbers n).put (some i) (s.charge l U i)
              (s.fill (numbers n) l g B d (U.erase i))) y) (B U)
          OK (L U) R ∧ credit (L U) (B U) ≤ credit (L U) R by
        have endp := this (s.last U) (fun _ m => m)
        exact ⟨endp.1,fun _ _ => endp.2⟩
      intro xs hx
      induction xs with
      | nil => exact ⟨a U hu sub,le_rfl⟩
      | cons i xs ix =>
        have hi := hx i List.mem_cons_self
        have ok := (ih (U.erase i) (Row.previous hi) (by simp [OK,numbers,credit])).1
        have b := ok.shifted ((h.next U hu i hi).trans (add_le_add_left (s.monotone le U i) _))
        obtain ⟨r,e⟩ := ix (fun j hj => hx j (List.mem_cons_of_mem _ hj))
        obtain ⟨r',e'⟩ := OK.add_left (n:=n) b r
        exact ⟨r',e.trans e'⟩
    · rw [ite_eq_right sub]
      exact ⟨zero,fun _ hs => (sub hs).elim⟩

lemma Lower.advance {s : Row n} {k l : ℕ} {L : Table n ℤ} {B : Table n Batch} {g : State n}
    (h : Lower s k L) (hk : 0 < k) (le : k ≤ l) (a : Ready s g L B) :
    Ready s g L (s.advance (numbers n) l g B) ∧
    (B univ).2 ≤ (s.advance (numbers n) l g B univ).2 := by
  have fee : (fun U => (numbers n).put none (s.fee l U) (B U)) = B := by
    funext U
    have nl : l ≠ 0 := by omega
    simp [numbers,Row.fee,nl,shift]
  unfold Row.advance
  rw [fee]
  have ok := h.fill_ok (Nat.succ_le_succ le) a (n+1)
  refine ⟨fun U hu _ => (ok U hu).1,?_⟩
  have inc := (ok _ s.full).2 (by omega) (subset_univ _)
  simpa [h.full,credit] using inc

/-- Every exterior point forces a nested ideal. Only the first one
has the special restriction from the two possible initial masks. -/
def Row.allowed (s : Row n) (k : ℕ) (forced g : State n) :=
  s.ideal g ∧ forced ⊆ g ∧ (k = 0 → s.first g)

def Row.legal (s : Row n) : ℕ → State n → List (State n) → Prop
  | _, _, [] => True
  | k, f, g :: gs => s.allowed k f g ∧ s.legal (k+1) g gs

theorem Lower.forever {s : Row n} {k l : ℕ} {L : Table n ℤ} {B : Table n Batch} {g : State n}
    (h : Lower s k L) (hk : 0 < k) (le : k ≤ l) (a : Ready s g L B)
    {gs : List (State n)} (ok : s.legal (l+1) g gs) :
    (B univ).2 ≤ (s.run (numbers n) l (g::gs) B univ).2 := by
  induction gs generalizing l g B with
  | nil =>
    rw [Row.run,Row.run]
    exact (h.advance hk le a).2
  | cons w gs ih =>
    rw [Row.legal] at ok
    obtain ⟨r,t⟩ := h.advance hk le a
    rw [Row.run]
    exact t.trans (ih (by omega) (fun U hu sub => r U hu (ok.1.2.1.trans sub)) ok.2)

end Aigner.Observations
