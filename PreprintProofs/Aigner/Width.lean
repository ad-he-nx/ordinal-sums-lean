module

public import Mathlib.Order.Antichain
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
The ordinal-sum to width implication of Henriksson, Theorem 1.
The orientation of a rank bijection is inverse to the enumeration convention
in PaperLib.Order.Extension.LinearExtension.
-/
namespace Aigner
open scoped Classical
variable (P : Type) [Fintype P] [PartialOrder P]

/-- Every strictly monotone bijection to the rank set occurs once. -/
noncomputable def extensions : Finset (P ≃ Fin (Fintype.card P)) :=
  Finset.univ.filter fun f => StrictMono f

noncomputable def prob (x y : P) : ℚ :=
  ((extensions P |>.filter fun f => f x < f y).card : ℚ) / (extensions P).card

/-- This avoids giving a default maximum to an empty set of comparisons. -/
def HasBalance (d : ℚ) : Prop :=
  IsGreatest {r : ℚ | ∃ x y : P, x ≠ y ∧ r = min (prob P x y) (prob P y x)} d

/-- The order-theoretic width, as the maximum size of a finite antichain. -/
noncomputable def width : ℕ :=
  (Finset.univ.filter fun S : Finset P => IsAntichain (· ≤ ·) (S : Set P)).sup Finset.card

variable {P}

/-- A block has at most three points and the outer two of a triple are comparable.
The remaining non-comparabilities are used by the classification, not the bound. -/
def SmallBlock (b : List P) : Prop :=
  (∃ x : P, b = [x]) ∨ ∃ x y z : P, b = [x,y,z] ∧ x < z

omit [Fintype P] in
theorem block_bound {S : Finset P} (ha : IsAntichain (· ≤ ·) (S : Set P))
    {b : List P} (hb : SmallBlock b) (hs : ∀ x ∈ S, x ∈ b) : S.card ≤ 2 := by
  rcases hb with ⟨x, rfl⟩ | ⟨x,y,z,rfl,hxz⟩
  · have sub : S ⊆ ({x,x} : Finset P) := by
      intro w hw
      simpa using hs w hw
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · by_cases hx : x ∈ S
    · have hz : z ∉ S := fun hz => hxz.ne (ha.eq hx hz hxz.le)
      have sub : S ⊆ ({x,y} : Finset P) := by
        intro w hw
        have h := hs w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · simp
        · simp
        · exact (hz hw).elim
      exact (Finset.card_le_card sub).trans Finset.card_le_two
    · have sub : S ⊆ ({y,z} : Finset P) := by
        intro w hw
        have h := hs w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        simpa using h.resolve_left (fun e => hx (e ▸ hw))
      exact (Finset.card_le_card sub).trans Finset.card_le_two

/- Antichains cannot straddle two different ordinal summands. -/
omit [Fintype P] in
theorem ordinal_bound {S : Finset P} (ha : IsAntichain (· ≤ ·) (S : Set P))
    (B : List (List P))
    (cover : ∀ x ∈ S, x ∈ B.flatten)
    (ord : B.Pairwise fun l r => ∀ x ∈ l, ∀ y ∈ r, x < y)
    (blocks : ∀ b ∈ B, SmallBlock b) : S.card ≤ 2 := by
  induction B with
  | nil =>
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      simpa using cover x hx
    simp [this]
  | cons b B ih =>
    obtain ⟨lead,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : ∃ x ∈ S, x ∈ b
    · obtain ⟨x,hx,hxb⟩ := h
      refine block_bound ha (blocks b (by simp)) ?_
      intro y hy
      rcases List.mem_append.mp (show y ∈ b ++ B.flatten from cover y hy) with h | h
      · exact h
      obtain ⟨c,hc,hyc⟩ := List.mem_flatten.mp h
      have hxy := lead c hc x hxb y hyc
      exact (hxy.ne (ha.eq hx hy hxy.le)).elim
    · refine ih ?_ tail (fun c hc => blocks c (by simp [hc]))
      intro x hx
      exact (List.mem_append.mp (show x ∈ b ++ B.flatten from cover x hx)).resolve_left
        (fun hxb => h ⟨x,hx,hxb⟩)

/-- The hypothesis here is weaker than condition (3) of the preprint. -/
theorem width_eq_two_of_blocks
    (nonchain : ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x)
    (B : List (List P)) (cover : ∀ x, x ∈ B.flatten)
    (ord : B.Pairwise fun l r => ∀ x ∈ l, ∀ y ∈ r, x < y)
    (blocks : ∀ b ∈ B, SmallBlock b) : width P = 2 := by
  apply le_antisymm
  · unfold width
    apply Finset.sup_le_iff.mpr
    intro S h
    exact ordinal_bound (Finset.mem_filter.mp h).2 B (fun x _ => cover x) ord blocks
  · obtain ⟨x,y,hxy,hyx⟩ := nonchain
    have ne : x ≠ y := fun e => hxy e.le
    have ha : IsAntichain (· ≤ ·) (({x,y} : Finset P) : Set P) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isAntichain_insert]
      exact ⟨.singleton, fun _ h _ => by
        obtain rfl := Set.mem_singleton_iff.mp h
        exact ⟨hxy,hyx⟩⟩
    unfold width
    exact Finset.le_sup_of_le (b := ({x,y} : Finset P))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      (Finset.card_pair_eq_two_iff.mpr ne).ge

end Aigner
