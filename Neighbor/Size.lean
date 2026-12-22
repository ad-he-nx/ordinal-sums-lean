module

public import Neighbor.Tests

@[expose] public section

/-! The exact maximum number of indispensable comparisons for a prescribed
linear extension, in terms of size and an upper bound on the width. -/
namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}

def AtMostWidth (α : Type*) [PartialOrder α] (w : ℕ) : Prop :=
  ∀ C : Finset α, (∀ a ∈ C, ∀ b ∈ C, a ≤ b → a = b) → C.card ≤ w

def incoming (r : α → ℕ) (b : α) := univ.filter fun a => Terminal r a b

def size (r : α → ℕ) := ∑ b, (incoming r b).card

def area (n k : ℕ) := ∑ i ∈ range n, min i k

variable {r : α → ℕ} {a b : α} {k : ℕ}

theorem distinct_sources (h : StrictMono r) (y : α) (w : AtMostWidth α (k+1)) :
    (incoming r y).card ≤ k := by
  let C := incoming r y
  have f : ∀ a ∈ C, Terminal r a y := fun _ h => (mem_filter.mp h).2
  have no : y ∉ C := fun u => (f y u).1.false
  have d : (insert y C).card ≤ k+1 := by
    apply w
    intro a ha b hb le
    by_contra ne
    have l := h (lt_of_le_of_ne le ne)
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · exact ne rfl
    · exact l.asymm (f b v).1
    · exact (f a u).2.1 le
    exact ((f a u).2.2 b l (f b v).1).1 le
  rw [card_insert_of_notMem no] at d
  exact Nat.le_of_succ_le_succ d

omit [PartialOrder α] [DecidableEq α] in
theorem positions (one : Function.Injective r) (len : ∀ a, r a < Fintype.card α) :
    univ.image r = range (Fintype.card α) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (len a)
  rw [card_image_of_injective _ one,card_univ,card_range]

theorem size_le (h : StrictMono r) (one : Function.Injective r)
    (len : ∀ a, r a < Fintype.card α) (w : AtMostWidth α (k+1)) :
    size r ≤ area (Fintype.card α) k := by
  unfold size area
  rw [←positions one len,sum_image one.injOn]
  apply sum_le_sum
  intro b _
  refine le_min ?_ (distinct_sources h b w)
  rw [←card_range (r b)]
  apply card_le_card_of_injOn r _ one.injOn
  intro a ha
  exact mem_range.mpr (mem_filter.mp ha).2.1

theorem area_eq {n k : ℕ} (h : k ≤ n) : 2 * area n k + k*(k+1) = 2*k*n := by
  have base : ∀ j : ℕ, 2 * ∑ i ∈ range j, i + j*(j+1) = 2*j*j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      nlinarith
  induction n,h using Nat.le_induction with
  | base =>
    have e : area k k = ∑ i ∈ range k, i := by
      exact sum_congr rfl fun i hi => min_eq_left (mem_range.mp hi).le
    rw [e]
    exact base k
  | succ n le ih =>
    unfold area at *
    rw [sum_range_succ,min_eq_right le]
    nlinarith

/-- The order on the numbers from zero to n-1 in which a gap of at least
k+1 is required for strict comparison. -/
@[instance_reducible] def bandOrder (n k : ℕ) : PartialOrder (Fin n) where
  lt a b := a.val+k < b.val
  lt_iff_le_not_ge := by intro a b;omega
  le a b := a = b ∨ a.val+k < b.val
  le_refl _ := Or.inl rfl
  le_trans := by
    intro a b c h g
    rcases h with rfl|h <;> rcases g with rfl|g <;> first | exact .inl rfl | exact .inr (by omega)
  le_antisymm := by
    intro a b h g
    omega

theorem attains (n k : ℕ) :
    ∃ (β : Type) (_ : PartialOrder β) (_ : Fintype β) (_ : DecidableEq β) (r : β → ℕ),
      Fintype.card β = n ∧ StrictMono r ∧ Function.Injective r ∧
      (∀ a, r a < n) ∧ AtMostWidth β (k+1) ∧ size r = area n k := by
  let _ : PartialOrder (Fin n) := bandOrder n k
  let r := fun a : Fin n => a.val
  have injr : Function.Injective r := Fin.val_injective
  have h : StrictMono r := by
    intro a b e
    change a.val + k < b.val at e
    unfold r
    omega
  have len : ∀ a, r a < n := fun a => a.isLt
  have bound : AtMostWidth (Fin n) (k+1) := by
    intro C c
    rcases C.eq_empty_or_nonempty with e|ne
    · simp [e]
    obtain ⟨m,hm,low⟩ := exists_min_image C r ne
    have sub : C.image r ⊆ Ico (r m) (r m + (k+1)) := by
      intro i hi
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
      refine mem_Ico.mpr ⟨low b hb,?_⟩
      by_contra! p
      have u : m = b ∨ m.val + k < b.val := Or.inr (by change r m + k < r b;omega)
      have := c m hm b hb u
      subst b
      omega
    have v := card_le_card sub
    rw [card_image_of_injective _ injr,Nat.card_Ico] at v
    omega
  refine ⟨Fin n,inferInstance,inferInstance,inferInstance,r,Fintype.card_fin _,h,injr,len,bound,?_⟩
  apply le_antisymm
  · simpa only [Fintype.card_fin] using size_le h injr (by simpa using len) bound
  unfold size area
  have e : univ.image r = range n := by
    simpa only [Fintype.card_fin] using positions injr (by simpa using len)
  rw [←e,sum_image injr.injOn]
  apply sum_le_sum
  intro b _
  have sub : Ico (r b-k) (r b) ⊆ (incoming r b).image r := by
    intro i hi
    obtain ⟨lo,lt⟩ := mem_Ico.mp hi
    let a : Fin n := ⟨i,lt.trans (len b)⟩
    have val : r a = i := rfl
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,val⟩
    · omega
    · rintro (eq|g)
      · have := congrArg r eq;omega
      · change r a + k < r b at g;omega
    intro z az zb
    constructor
    · rintro (eq|g)
      · have := congrArg r eq;omega
      · change r a + k < r z at g;omega
    · rintro (eq|g)
      · have := congrArg r eq;omega
      · change r z + k < r b at g;omega
  have v := card_le_card sub
  rw [Nat.card_Ico,card_image_of_injective _ injr] at v
  omega

end
end Neighbor

