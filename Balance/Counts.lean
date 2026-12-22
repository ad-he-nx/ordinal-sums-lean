module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Steps

@[expose] public section

/-! The entries of a row are weights of ideals. Each rank occurs once,
and summing over the two possible ranks realizes the push operation. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

def rowR (A : Finset α) (k : ℕ) (W : Finset α → ℤ) : Row :=
  (List.range (spanR A k)).map (fun i => W (cell A k (loR A k+i)))

def FR (A : Finset α) (k : ℕ) := rowR A k E
def GR (A : Finset α) (k : ℕ) := rowR A k (fun S => E (univ \ S))

def fibre (A : Finset α) (k i : ℕ) : Finset (Finset α) :=
  (levels k).filter (fun S => rnk A S = loR A k+i)

def prevFibre (A : Finset α) (k i : ℕ) : Finset (Finset α) :=
  (levels k).filter (fun S => rnk A S + 1 = loR A k+i)

def duo (A : Finset α) (k i : ℕ) := prevFibre A k i ∪ fibre A k i

@[simp] theorem rowR_len (A : Finset α) (k : ℕ) (W : Finset α → ℤ) :
    (rowR A k W).length = spanR A k := by simp [rowR]

@[simp] theorem FR_len (A : Finset α) (k : ℕ) : (FR A k).length = spanR A k := rowR_len _ _ _
@[simp] theorem GR_len (A : Finset α) (k : ℕ) : (GR A k).length = spanR A k := rowR_len _ _ _

theorem rowR_at (A : Finset α) (k : ℕ) (W : Finset α → ℤ) {i : ℕ} (h : i < spanR A k) :
    at0 (rowR A k W) i = W (cell A k (loR A k+i)) := by
  rw [at0_in (by simpa using h)]
  simp [rowR]

theorem Two.cell_at {A : Finset α} (ch : Two A) {k i : ℕ} (hk : k ≤ Fintype.card α)
    (h : i < spanR A k) :
    cell A k (loR A k+i) ∈ levels k ∧ rnk A (cell A k (loR A k+i)) = loR A k+i := by
  apply ch.cell_prop hk (by omega)
  unfold spanR at h; omega

theorem Two.sum_rowR {A : Finset α} (ch : Two A) {k : ℕ} (hk : k ≤ Fintype.card α)
    (W : Finset α → ℤ) (i : ℕ) :
    ∑ S ∈ fibre A k i, W S = at0 (rowR A k W) i := by
  by_cases h : i < spanR A k
  · obtain ⟨cm,cr⟩ := ch.cell_at hk h
    have e : fibre A k i={cell A k (loR A k+i)} := by
      ext S
      rw [fibre,mem_filter,mem_singleton]
      constructor
      · rintro ⟨s,a⟩;exact ch.ident s cm (a.trans cr.symm)
      rintro rfl;exact ⟨cm,cr⟩
    rw [e,sum_singleton,rowR_at _ _ _ h]
  · have e : fibre A k i=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S s
      obtain ⟨sm,sr⟩ := mem_filter.mp s
      have b := in_range A sm
      unfold spanR at h;omega
    rw [e,sum_empty,at0_out (by rw [rowR_len];omega)]

theorem Two.sum_prev {A : Finset α} (ch : Two A) {k : ℕ} (hk : k ≤ Fintype.card α)
    (W : Finset α → ℤ) (i : ℕ) :
    ∑ S ∈ prevFibre A k i, W S = at0 (0::rowR A k W) i := by
  cases i with
  | zero =>
    have e : prevFibre A k 0=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S s
      obtain ⟨sm,sr⟩ := mem_filter.mp s
      have b := in_range A sm
      omega
    rw [e,sum_empty,at0_cons_zero]
  | succ i =>
    have e : prevFibre A k (i+1) = fibre A k i := by
      ext S
      rw [prevFibre,fibre,mem_filter,mem_filter,←Nat.add_assoc,Nat.add_right_cancel_iff]
    rw [e,at0_cons_succ,ch.sum_rowR hk]

theorem mem_duo {A S : Finset α} {k i : ℕ} :
    S ∈ duo A k i ↔ S ∈ levels k ∧
      (rnk A S+1=loR A k+i ∨ rnk A S=loR A k+i) := by
  simp only [duo,mem_union,prevFibre,fibre,mem_filter]
  tauto

theorem Two.sum_duo {A : Finset α} (ch : Two A) {k : ℕ} (hk : k ≤ Fintype.card α)
    (W : Finset α → ℤ) (s : Step) (i : ℕ) (h : i < (push s (rowR A k W)).length) :
    ∑ S ∈ duo A k (i+s.left), W S = at0 (push s (rowR A k W)) i := by
  have sep : Disjoint (prevFibre A k (i+s.left)) (fibre A k (i+s.left)) := by
    rw [Finset.disjoint_left]
    intro S a b
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    omega
  rw [duo,sum_union sep,ch.sum_prev hk,ch.sum_rowR hk,push_at s _ _ h]

theorem row_ext {f g : Row} (len : f.length=g.length)
    (p : ∀ i, i < f.length → at0 f i = at0 g i) : f=g := by
  apply List.ext_getElem len
  intro i fi gi
  rw [←at0_in fi,←at0_in gi,p i fi]

end
end Balance
