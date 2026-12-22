module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Split
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Ranks of ideals of a poset covered by two disjoint chains. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

def InChain (A : Finset α) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ A → x ≤ y ∨ y ≤ x

structure Two (A : Finset α) : Prop where
  first : InChain A
  second : InChain Aᶜ

def Indecomp (α : Type*) [PartialOrder α] [DecidableEq α] [Fintype α] : Prop :=
  ∀ S : Finset α, Down S → S.Nonempty → S ≠ univ →
    ∃ x ∈ S, ∃ y ∉ S, ¬ x ≤ y

def rnk (A S : Finset α) := (S ∩ A).card

def levels (k : ℕ) : Finset (Finset α) :=
  univ.powerset.filter (fun S => S.card=k ∧ Down S)

omit [DecidableEq α] in
theorem mem_levels {S : Finset α} {k : ℕ} :
    S ∈ levels k ↔ S.card=k ∧ Down S := by simp [levels]

omit [DecidableEq α] [Fintype α] in
theorem empty_down : Down (∅ : Finset α) := by simp [Down]
omit [DecidableEq α] in
theorem all_down : Down (univ : Finset α) := by simp [Down]

theorem exists_stage {I J : Finset α} {k : ℕ} (sub : I ⊆ J) (di : Down I) (dj : Down J)
    (lo : I.card ≤ k) (hi : k ≤ J.card) :
    ∃ S ∈ levels k, I ⊆ S ∧ S ⊆ J := by
  obtain ⟨l,hl⟩ := ext_nonempty (J \ I)
  obtain ⟨a,b,c,d⟩ := stage_bounds hl sub di dj lo hi
  exact ⟨_,mem_levels.mpr ⟨c,d⟩,a,b⟩

theorem levels_nonempty {k : ℕ} (hk : k ≤ Fintype.card α) :
    (levels (α := α) k).Nonempty := by
  obtain ⟨S,hS,-⟩ := exists_stage (empty_subset _) empty_down all_down
    (by simp) (by simpa using hk : k ≤ (univ : Finset α).card)
  exact ⟨S,hS⟩

omit [PartialOrder α] in
theorem rnk_add (A S : Finset α) : rnk A S + rnk Aᶜ S = S.card := by
  have e : S ∩ Aᶜ = S \ A := by ext; simp
  rw [rnk,rnk,e,card_inter_add_card_sdiff]

omit [PartialOrder α] [Fintype α] in
theorem rnk_mono {A S T : Finset α} (h : S ⊆ T) : rnk A S ≤ rnk A T :=
  card_le_card (inter_subset_inter h (Subset.refl A))

omit [PartialOrder α] in
theorem rnk_step (A : Finset α) {S T : Finset α} (h : S ⊆ T) (c : T.card=S.card+1) :
    rnk A S ≤ rnk A T ∧ rnk A T ≤ rnk A S+1 := by
  refine ⟨rnk_mono h,?_⟩
  have m : rnk Aᶜ S ≤ rnk Aᶜ T := rnk_mono h
  have s := rnk_add A S
  have t := rnk_add A T
  omega

omit [Fintype α] in
theorem InChain.nested {A S T : Finset α} (ch : InChain A)
    (ds : Down S) (dt : Down T) (r : rnk A S ≤ rnk A T) : S ∩ A ⊆ T ∩ A := by
  intro x hx
  by_contra ne
  obtain ⟨xs,xa⟩ := mem_inter.mp hx
  have sub : T ∩ A ⊆ S ∩ A := by
    intro y hy
    obtain ⟨yt,ya⟩ := mem_inter.mp hy
    rcases ch xa ya with h|h
    · exact False.elim (ne (mem_inter.mpr ⟨dt h yt,xa⟩))
    exact mem_inter.mpr ⟨ds h xs,ya⟩
  exact (Nat.not_lt_of_ge r) (card_lt_card ⟨sub,fun hh => ne (hh hx)⟩)

theorem Two.sub {A S T : Finset α} (ch : Two A) (ds : Down S) (dt : Down T)
    (a : rnk A S ≤ rnk A T) (b : rnk Aᶜ S ≤ rnk Aᶜ T) : S ⊆ T := by
  intro x xs
  by_cases xa : x ∈ A
  · exact (mem_inter.mp (ch.first.nested ds dt a (mem_inter.mpr ⟨xs,xa⟩))).1
  exact (mem_inter.mp (ch.second.nested ds dt b
    (mem_inter.mpr ⟨xs,mem_compl.mpr xa⟩))).1

theorem Two.ident {A S T : Finset α} {k : ℕ} (ch : Two A)
    (s : S ∈ levels k) (t : T ∈ levels k) (r : rnk A S = rnk A T) : S=T := by
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  obtain ⟨ct,dt⟩ := mem_levels.mp t
  have hs := rnk_add A S
  have ht := rnk_add A T
  exact eq_of_subset_of_card_le (ch.sub ds dt r.le (by omega)) (by omega)

theorem Two.neighbours {A S T : Finset α} {k : ℕ} (ch : Two A)
    (s : S ∈ levels k) (t : T ∈ levels (k+1)) :
    S ⊆ T ↔ rnk A S+1=rnk A T ∨ rnk A S=rnk A T := by
  obtain ⟨cs,ds⟩ := mem_levels.mp s
  obtain ⟨ct,dt⟩ := mem_levels.mp t
  have hs := rnk_add A S
  have ht := rnk_add A T
  constructor
  · intro sub
    have m := rnk_step A sub (by omega)
    omega
  · intro a
    exact ch.sub ds dt (by omega) (by omega)

end
end Balance
