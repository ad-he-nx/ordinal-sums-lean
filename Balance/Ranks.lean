module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Exchange

@[expose] public section

/-! The ranks of each nonempty level fill the entire interval [loR,hiR]. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

def spectrum (A : Finset α) (k : ℕ) := (levels k).image (rnk A)

theorem spectrum_nonempty (A : Finset α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    (spectrum A k).Nonempty := (levels_nonempty hk).image _

def loR (A : Finset α) (k : ℕ) : ℕ :=
  if h : k ≤ Fintype.card α then (spectrum A k).min' (spectrum_nonempty A h) else 0

def hiR (A : Finset α) (k : ℕ) : ℕ :=
  if h : k ≤ Fintype.card α then (spectrum A k).max' (spectrum_nonempty A h) else 0

def spanR (A : Finset α) (k : ℕ) := hiR A k + 1 - loR A k

theorem lo_attain (A : Finset α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    ∃ S ∈ levels k, rnk A S = loR A k := by
  rw [loR,dite_eq_left hk]
  exact mem_image.mp (Finset.min'_mem _ _)

theorem hi_attain (A : Finset α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    ∃ S ∈ levels k, rnk A S = hiR A k := by
  rw [hiR,dite_eq_left hk]
  exact mem_image.mp (Finset.max'_mem _ _)

theorem in_range (A : Finset α) {S : Finset α} {k : ℕ} (s : S ∈ levels k) :
    loR A k ≤ rnk A S ∧ rnk A S ≤ hiR A k := by
  have hk : k ≤ Fintype.card α := by
    rw [←(mem_levels.mp s).1];exact card_le_univ _
  have m : rnk A S ∈ spectrum A k := mem_image_of_mem _ s
  rw [loR,hiR,dite_eq_left hk,dite_eq_left hk]
  exact ⟨Finset.min'_le _ _ m,Finset.le_max' _ _ m⟩

theorem interval_ok (A : Finset α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    loR A k ≤ hiR A k := by
  obtain ⟨_,s,e⟩ := lo_attain A hk
  exact e.ge.trans (in_range A s).2

theorem Two.fill {A : Finset α} (ch : Two A) {k r : ℕ} (hk : k ≤ Fintype.card α)
    (l : loR A k ≤ r) (u : r ≤ hiR A k) : ∃ S ∈ levels k, rnk A S=r := by
  obtain ⟨T,t,rt⟩ := hi_attain A hk
  induction r, l using Nat.le_induction with
  | base => exact lo_attain _ hk
  | succ r lr ih =>
    obtain ⟨S,s,rs⟩ := ih (by omega)
    obtain ⟨V,v,rv⟩ := ch.next s t (by omega)
    exact ⟨V,v,by omega⟩

def cell (A : Finset α) (k r : ℕ) : Finset α :=
  if h : ∃ S ∈ levels k, rnk A S = r then h.choose else ∅

theorem Two.cell_prop {A : Finset α} (ch : Two A) {k r : ℕ} (hk : k ≤ Fintype.card α)
    (l : loR A k ≤ r) (u : r ≤ hiR A k) :
    cell A k r ∈ levels k ∧ rnk A (cell A k r) = r := by
  have ex := ch.fill hk l u
  rw [cell,dite_eq_left ex]
  exact ex.choose_spec

theorem Two.thick {A : Finset α} (ch : Two A) (ind : Indecomp α) {k : ℕ}
    (h : 0 < k) (hk : k < Fintype.card α) : 2 ≤ spanR A k := by
  obtain ⟨S,s,rs⟩ := lo_attain A hk.le
  obtain ⟨T,t,ne⟩ := ind.other s h hk
  have a := in_range A t
  have b : rnk A T ≠ rnk A S := fun e => ne (ch.ident t s e)
  unfold spanR
  omega

theorem at_empty (A : Finset α) : loR A 0 = 0 ∧ hiR A 0 = 0 := by
  obtain ⟨S,s,e⟩ := lo_attain A (Nat.zero_le (Fintype.card α))
  obtain ⟨T,t,d⟩ := hi_attain A (Nat.zero_le (Fintype.card α))
  rw [←e,←d,card_eq_zero.mp (mem_levels.mp s).1,card_eq_zero.mp (mem_levels.mp t).1]
  simp [rnk]

theorem at_all (A : Finset α) :
    loR A (Fintype.card α) = A.card ∧ hiR A (Fintype.card α) = A.card := by
  obtain ⟨S,s,e⟩ := lo_attain A (le_refl (Fintype.card α))
  obtain ⟨T,t,d⟩ := hi_attain A (le_refl (Fintype.card α))
  rw [←e,←d,Finset.eq_univ_of_card S (mem_levels.mp s).1,
      Finset.eq_univ_of_card T (mem_levels.mp t).1]
  simp [rnk]

theorem ends_step (A : Finset α) {k : ℕ} (hk : k < Fintype.card α) :
    loR A k ≤ loR A (k+1) ∧ loR A (k+1) ≤ loR A k+1 ∧
    hiR A k ≤ hiR A (k+1) ∧ hiR A (k+1) ≤ hiR A k+1 := by
  have pre : ∀ T ∈ levels (α := α) (k+1),
      loR A k ≤ rnk A T ∧ rnk A T ≤ hiR A k + 1 := by
    intro T t
    obtain ⟨ct,dt⟩ := mem_levels.mp t
    obtain ⟨S,s,-,sub⟩ := exists_stage (empty_subset T) empty_down dt
      (by simp : (∅ : Finset α).card ≤ k) (by omega)
    have cs := (mem_levels.mp s).1
    have bound := in_range A s
    have step := rnk_step A sub (by omega)
    omega
  have post : ∀ S ∈ levels (α := α) k,
      loR A (k+1) ≤ rnk A S + 1 ∧ rnk A S ≤ hiR A (k+1) := by
    intro S s
    obtain ⟨cs,ds⟩ := mem_levels.mp s
    obtain ⟨T,t,sub,-⟩ := exists_stage (subset_univ S) ds all_down
      (by omega : S.card ≤ k+1) (by rw [card_univ];exact hk)
    have ct := (mem_levels.mp t).1
    have bound := in_range A t
    have step := rnk_step A sub (by omega)
    omega
  obtain ⟨S,s,rs⟩ := lo_attain A hk.le
  obtain ⟨T,t,rt⟩ := hi_attain A hk.le
  obtain ⟨M,m,rm⟩ := lo_attain (k:=k+1) A hk
  obtain ⟨N,n,rn⟩ := hi_attain (k:=k+1) A hk
  have := post S s
  have := post T t
  have := pre M m
  have := pre N n
  omega

end
end Balance
