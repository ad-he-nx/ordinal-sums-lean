module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import PreprintProofs.Aigner.Extract
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Allowed slots form an initial segment. The first moment of their
ranks can be evaluated with integer arithmetic. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {a b c : P}

lemma slot_range (c : P) (g : Ranks (Subtype R)) :
    (slots c g).image Fin.val = Finset.range (1+run c g) := by
  let T := (slots c g).image Fin.val
  have size : T.card = 1+run c g := by
    unfold T
    rw [Finset.card_image_of_injective _ Fin.val_injective,card_slots]
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_range]; exact size.ge)
  intro k hk
  apply Finset.mem_range.mpr
  rw [← size]
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
  have sub : Finset.range (j.val+1) ⊆ T := by
    intro x hx
    have le : x ≤ j.val := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    exact Finset.mem_image.mpr ⟨⟨x,le.trans_lt j.isLt⟩,
      mem_slots.mpr (fun _ lt => le.trans (mem_slots.mp hj _ lt)),rfl⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_range] at h
  exact h

lemma run_spec (c : P) (g : Ranks (Subtype R)) (i : ℕ) :
    i < run c g ↔ ∃ u : Subtype R, (g u).val = i ∧
      ∀ v : Subtype R, c < v.val → i < (g v).val := by
  have iff : i+1 ∈ (slots c g).image Fin.val ↔ i < run c g := by
    rw [slot_range,Finset.mem_range]
    omega
  rw [← iff]
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    have lt : i < Fintype.card (Subtype R) := by have := j.isLt; omega
    obtain ⟨u,hu⟩ := g.surjective ⟨i,lt⟩
    refine ⟨u,by rw [hu],fun v hv => ?_⟩
    have := mem_slots.mp hj v hv
    omega
  · rintro ⟨u,hu,h⟩
    exact Finset.mem_image.mpr ⟨⟨i+1,by have := (g u).isLt; omega⟩,mem_slots.mpr h,rfl⟩

lemma triangle (n : ℕ) : 2*∑ i ∈ Finset.range (1+n), i = n*(1+n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [← Nat.add_assoc,Finset.sum_range_succ,mul_add,ih]
    ring

lemma slot_sum (c : P) (g : Ranks (Subtype R)) :
    2*∑ j ∈ slots c g, j.val = run c g*(1+run c g) := by
  have h := triangle (run c g)
  rw [← slot_range,Finset.sum_image Fin.val_injective.injOn] at h
  exact h

noncomputable def rank (v : P) (f : Ranks P) := (f v).val+1

noncomputable def moment (R : P → Prop) (c : P) :=
  ∑ g ∈ extensions (Subtype R), run c g*(1+run c g)

lemma Frame.rank_sum (h : Frame R a b c) :
    2*∑ f ∈ starts a b, rank c f = 6*(starts a b).card+moment R c := by
  rw [h.total (rank c) (fun _ j => j.val+3) (fun _ _ _ p => by rw [rank,p.third])]
  have eq := h.total (fun _ => (1:ℕ)) (fun _ _ => 1) (fun _ _ _ _ => rfl)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  rw [eq,moment,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_add_distrib,mul_add,slot_sum,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  ring

lemma rank_first (a b : P) : ∑ f ∈ starts a b, rank a f = (starts a b).card := by
  have eq : ∀ f ∈ starts a b, rank a f = 1 := fun _ h => by rw [rank,(mem_starts.mp h).2.1]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

lemma rank_second (a b : P) : ∑ f ∈ starts a b, rank b f = (starts a b).card*2 := by
  have eq : ∀ f ∈ starts a b, rank b f = 2 := fun _ h => by rw [rank,(mem_starts.mp h).2.2]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]

end Aigner.Runs
