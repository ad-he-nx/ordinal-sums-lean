module

public import Independent.Inputs
public import Mathlib.Data.Finset.Max

@[expose] public section
/-!
The stopping calculation uses one specific lower bound. At each ideal, take
the minimum over single permitted additions, keeping the exterior position
fixed. This supplies all witnesses for the stopping rule. Counts in the
recursion are nonnegative by construction.
-/
namespace Aigner.Observations
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

def Row.choices (s : Row n) (U : State n) :=
  univ.filter (fun i => i ∉ U ∧ s.ideal (insert i U))

def Row.complete (s : Row n) (k : ℕ) : ℕ → Table n ℤ
  | 0, _ => 0
  | d+1, U =>
    let costs := (s.choices U).image
      (fun i => s.charge (k+1) (insert i U) i + s.complete k d (insert i U))
    if h : costs.Nonempty then costs.min' h else 0

def Row.lower (s : Row n) (k : ℕ) (U : State n) :=
  s.complete k (n-U.card) U

lemma Row.lower_ok (s : Row n) (k : ℕ) : Lower s k (s.lower k) := by
  constructor
  · simp [lower,complete]
  intro U hu i hi
  have mi := member hi
  have step : n - (U.erase i).card = n - U.card + 1 := by
    have le : U.card ≤ n := by simpa using card_le_univ U
    have gt : 0 < U.card := card_pos.mpr ⟨i,mi⟩
    rw [card_erase_of_mem mi]
    omega
  have c : i ∈ s.choices (U.erase i) :=
    mem_filter.mpr ⟨mem_univ _,notMem_erase i U,by rwa [insert_erase mi]⟩
  let f := fun j => s.charge (k+1) (insert j (U.erase i)) j +
    s.complete k (n-U.card) (insert j (U.erase i))
  have m : s.charge (k+1) U i + s.lower k U ∈ (s.choices (U.erase i)).image f :=
    mem_image.mpr ⟨i,c,by simp only [f,insert_erase mi,lower]⟩
  unfold lower
  rw [step,complete]
  rw [dite_eq_left (show ((s.choices (U.erase i)).image f).Nonempty from ⟨_,m⟩)]
  exact min'_le _ _ m

lemma Row.fill_nonneg (s : Row n) (k : ℕ) (g : State n) (B : Table n Batch)
    (h : ∀ U, 0 ≤ (B U).1) (d : ℕ) (U : State n) :
    0 ≤ (s.fill (numbers n) k g B d U).1 := by
  induction d generalizing U with
  | zero => rw [fill]; exact le_rfl
  | succ d ih =>
    rw [fill]
    split
    · induction s.last U with
      | nil => exact h U
      | cons i l hl => exact Int.add_nonneg (ih (U.erase i)) hl
    · exact le_rfl

/-- A bad entry prevents stopping precisely for next ideals contained in it. -/
def Row.bad (s : Row n) (k : ℕ) (g : State n) (B : Table n Batch) : Prop :=
  ∃ U, s.ideal U ∧ g ⊆ U ∧ credit (s.lower k U) (B U) < 0

/-- A bounded recursion on integers. At the root every legal child is visited.
Everywhere else a child is visited only if a bad entry remains above it. -/
def Row.visit (s : Row n) : ℕ → ℕ → State n → Table n Batch → Prop
  | 0, k, f, B =>
    0 < (B univ).2 ∧ ∀ g, s.allowed k f g → 0 < k ∧ ¬ s.bad k g B
  | d+1, k, f, B =>
    0 < (B univ).2 ∧ ∀ g, s.allowed k f g → (k = 0 ∨ s.bad k g B) →
      s.visit d (k+1) g (s.advance (numbers n) k g B)

lemma Row.stop {s : Row n} {k : ℕ} {g : State n} {B : Table n Batch}
    (h : ∀ U, 0 ≤ (B U).1) (p : 0 < k) (clear : ¬ s.bad k g B) :
    s.closed k g B := by
  refine ⟨p,s.lower k,s.lower_ok k,?_⟩
  intro U ideal sub
  exact ⟨h U,le_of_not_gt (fun l => clear ⟨U,ideal,sub,l⟩)⟩

theorem Row.visit_sound {s : Row n} {d k : ℕ} {f : State n} {B : Table n Batch}
    (h : ∀ U, 0 ≤ (B U).1) (v : s.visit d k f B) : s.check d k f B := by
  induction d generalizing k f B with
  | zero =>
    rw [visit] at v
    rw [check]
    exact ⟨v.1,fun g a => stop h (v.2 g a).1 (v.2 g a).2⟩
  | succ d ih =>
    rw [visit] at v
    rw [check]
    refine ⟨v.1,?_⟩
    intro g a
    by_cases next : k = 0 ∨ s.bad k g B
    · right
      apply ih _ (v.2 g a next)
      intro U
      unfold advance
      apply fill_nonneg
      exact fun V => h V
    · push Not at next
      exact Or.inl (stop h (Nat.pos_of_ne_zero next.1) next.2)

theorem Row.visit_initial (s : Row n) (v : s.visit s.horizon 0 ∅ s.initial) :
    s.check s.horizon 0 ∅ s.initial := by
  apply visit_sound _ v
  intro U
  apply fill_nonneg
  intro V
  split <;> simp

end
end Aigner.Observations

namespace Aigner.Runs.Scores
open scoped Classical

def IntegerTests : Prop :=
  ∀ c ∈ packets, c.row.visit c.h 0 ∅ c.row.initial

theorem checks_of_integers (v : IntegerTests) : RowTests :=
  fun c m => c.row.visit_initial (v c m)

end Aigner.Runs.Scores

