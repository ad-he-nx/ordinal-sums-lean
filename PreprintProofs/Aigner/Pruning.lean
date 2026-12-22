module

public import PreprintProofs.Aigner.Stopping

@[expose] public section

/-! A bounded proof tree for the stopping argument. A child is required
exactly when testing all still relevant ideals fails to close the branch.
Its current table includes even the previously resolved ideals. -/
namespace Aigner.Observations
open Finset
open scoped Classical
variable {n : ℕ}

def Row.closed (s : Row n) (k : ℕ) (g : State n) (B : Table n Batch) :=
  0 < k ∧ ∃ L, Lower s k L ∧ Ready s g L B

def Row.check (s : Row n) : ℕ → ℕ → State n → Table n Batch → Prop
  | 0, k, f, B =>
    0 < (B univ).2 ∧ ∀ g, s.allowed k f g → s.closed k g B
  | d+1, k, f, B =>
    0 < (B univ).2 ∧ ∀ g, s.allowed k f g → s.closed k g B ∨
      s.check d (k+1) g (s.advance (numbers n) k g B)

lemma Row.closed_positive {s : Row n} {k : ℕ} {g : State n} {B : Table n Batch}
    (h : s.closed k g B) (pos : 0 < (B univ).2)
    {gs : List (State n)} (ok : s.legal (k+1) g gs) :
    0 < (s.run (numbers n) k (g::gs) B univ).2 := by
  obtain ⟨hk,L,lower,ready⟩ := h
  exact pos.trans_le (lower.forever hk le_rfl ready ok)

theorem Row.check_sound {s : Row n} {d k : ℕ} {f : State n} {B : Table n Batch}
    (h : s.check d k f B) {gs : List (State n)} (ok : s.legal k f gs) :
    0 < (s.run (numbers n) k gs B univ).2 := by
  induction d generalizing gs k f B with
  | zero =>
    rw [check] at h
    cases gs with
    | nil => exact h.1
    | cons g gs =>
      rw [legal] at ok
      exact closed_positive (h.2 _ ok.1) h.1 ok.2
  | succ d ih =>
    rw [check] at h
    cases gs with
    | nil => exact h.1
    | cons g gs =>
      rw [legal] at ok
      rcases h.2 _ ok.1 with closed | more
      · exact closed_positive closed h.1 ok.2
      · rw [run]
        exact ih more ok.2

theorem Row.positive {s : Row n} (h : s.check s.horizon 0 ∅ s.initial)
    {gs : List (State n)} (ok : s.legal 0 ∅ gs) :
    0 < ((s.strings gs).map Prod.snd).sum := by
  change 0 < (tally (s.strings gs)).2
  rw [s.exact_total]
  exact check_sound h ok

/-- The order on the exterior may vary. Each legal order contributes
strictly positively, including orders longer than the check horizon. -/
theorem Row.exclusion {s : Row n} {ι : Type} [Fintype ι] [Nonempty ι]
    (check : s.check s.horizon 0 ∅ s.initial) (obs : ι → List (State n))
    (ok : ∀ i, s.legal 0 ∅ (obs i))
    (expect : (∑ i, ((s.strings (obs i)).map Prod.snd).sum) ≤ 0) : False := by
  have pos := Finset.sum_pos (s:=Finset.univ)
    (f:=fun i => ((s.strings (obs i)).map Prod.snd).sum)
    (fun i _ => positive check (ok i)) univ_nonempty
  exact (not_lt.mpr expect) pos

end Aigner.Observations
