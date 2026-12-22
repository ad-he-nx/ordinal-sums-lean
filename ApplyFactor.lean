module

public import PreprintProofs.Aigner.Blocks
public import PreprintProofs.Aigner.Induced

@[expose] public section

/-! Uniformity on an ordinal summand. Sort each restriction of a rank
bijection and concatenate by adding the size of the first summand.
This works for empty summands, singletons and the three-point block. -/
namespace Aigner.Factor
open Finset
open scoped Classical
noncomputable section

def sortRank {S : Type} [Fintype S] (k : S → ℕ) (inj : Function.Injective k) : Ranks S :=
  letI := LinearOrder.lift' k inj
  (Fintype.orderIsoFinOfCardEq S rfl).symm.toEquiv

lemma sorted {S : Type} [Fintype S] (k : S → ℕ) (inj : Function.Injective k) (u v : S) :
    sortRank k inj u < sortRank k inj v ↔ k u < k v := by
  let _ := LinearOrder.lift' k inj
  exact (Fintype.orderIsoFinOfCardEq S rfl).symm.lt_iff_lt

lemma by_order {S : Type} [Fintype S] (f g : Ranks S)
    (h : ∀ u v, f u < f v ↔ g u < g v) : f = g := by
  apply Equiv.ext
  intro u
  exact le_antisymm (Runs.compare_ranks f g (fun i j => (h i j).mpr) u)
    (Runs.compare_ranks g f (fun i j => (h i j).mp) u)

variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop}

def complement (R : P → Prop) (u : P) : Prop := ¬ R u
abbrev bot (R : P → Prop) := Subtype (complement R)
abbrev top (R : P → Prop) := Subtype R

def restrict (R : P → Prop) (f : Ranks P) : Ranks (top R) :=
  sortRank (fun u : top R => (f u.val).val)
    (fun _ _ h => Subtype.ext (f.injective (Fin.ext h)))

omit [PartialOrder P] in
lemma order (R : P → Prop) (f : Ranks P) (u v : top R) :
    restrict R f u < restrict R f v ↔ f u.val < f v.val :=
  sorted (fun u : top R => (f u.val).val) _ u v

lemma member (R : P → Prop) {f : Ranks P} (h : f ∈ extensions P) :
    restrict R f ∈ extensions (top R) :=
  mem_extensions.mpr (fun u v hv => (order R f u v).mpr (mem_extensions.mp h hv))

def Cut (R : P → Prop) := ∀ u v, ¬ R u → R v → u < v

def pair (R : P → Prop) (f : Ranks P) : Ranks (bot R) × Ranks (top R) :=
  (restrict (complement R) f,restrict R f)

lemma Cut.inj (c : Cut R) {f g : Ranks P} (hf : f ∈ extensions P) (hg : g ∈ extensions P)
    (h : pair R f = pair R g) : f = g := by
  have up : restrict R f = restrict R g := congrArg Prod.snd h
  have low : restrict (complement R) f = restrict (complement R) g := congrArg Prod.fst h
  apply by_order
  intro u v
  by_cases a : R u
  · by_cases b : R v
    · exact (order R f ⟨u,a⟩ ⟨v,b⟩).symm.trans (up.symm ▸ order R g ⟨u,a⟩ ⟨v,b⟩)
    · exact iff_of_false (mem_extensions.mp hf (c v u b a)).not_gt
        (mem_extensions.mp hg (c v u b a)).not_gt
  by_cases b : R v
  · exact iff_of_true (mem_extensions.mp hf (c u v a b)) (mem_extensions.mp hg (c u v a b))
  exact (order (complement R) f (⟨u,a⟩ : bot R) ⟨v,b⟩).symm.trans
    (low.symm ▸ order (complement R) g ⟨u,a⟩ ⟨v,b⟩)

def key (R : P → Prop) (l : Ranks (bot R)) (r : Ranks (top R)) (v : P) :=
  if h : R v then Fintype.card (bot R) + (r ⟨v,h⟩).val else (l ⟨v,h⟩).val

lemma Cut.onto (c : Cut R) {l : Ranks (bot R)} {r : Ranks (top R)}
    (hl : l ∈ extensions (bot R)) (hr : r ∈ extensions (top R)) :
    ∃ f ∈ extensions P, pair R f = (l,r) := by
  let k := key R l r
  have a (v : P) (b : R v) : k v = Fintype.card (bot R) + (r ⟨v,b⟩).val :=
    dite_eq_left b
  have z (v : P) (b : ¬ R v) : k v = (l ⟨v,b⟩).val := dite_eq_right b
  have sep (u v : P) (nu : ¬ R u) (rv : R v) : k u < k v := by
    rw [z u nu,a v rv]
    exact (l ⟨u,nu⟩).isLt.trans_le (Nat.le_add_right ..)
  have inj : Function.Injective k := by
    intro u v eq
    by_cases i : R u
    · by_cases j : R v
      · rw [a u i,a v j] at eq
        exact congrArg Subtype.val (r.injective (Fin.ext (Nat.add_left_cancel eq)))
      · exact ((sep v u j i).ne eq.symm).elim
    by_cases j : R v
    · exact ((sep u v i j).ne eq).elim
    rw [z u i,z v j] at eq
    exact congrArg Subtype.val (l.injective (Fin.ext eq))
  refine ⟨sortRank k inj,mem_extensions.mpr ?_,Prod.ext ?_ ?_⟩
  · intro u v lt
    apply (sorted k inj u v).mpr
    by_cases i : R u
    · by_cases j : R v
      · rw [a u i,a v j,Nat.add_lt_add_iff_left]
        exact mem_extensions.mp hr (show (⟨u,i⟩ : top R) < ⟨v,j⟩ from lt)
      · exact (lt.asymm (c v u j i)).elim
    by_cases j : R v
    · exact sep u v i j
    rw [z u i,z v j]
    exact mem_extensions.mp hl (show (⟨u,i⟩ : bot R) < ⟨v,j⟩ from lt)
  · apply by_order
    intro u v
    exact (order (complement R) (sortRank k inj) u v).trans
      ((sorted k inj u.val v.val).trans (by rw [z _ u.property,z _ v.property]; rfl))
  · apply by_order
    intro u v
    exact (order R (sortRank k inj) u v).trans
      ((sorted k inj u.val v.val).trans (by rw [a _ u.property,a _ v.property,Nat.add_lt_add_iff_left]; rfl))

lemma Cut.count (c : Cut R) (S : Finset (Ranks (top R))) (valid : S ⊆ extensions (top R)) :
    ((extensions P).filter (fun f => restrict R f ∈ S)).card =
      (extensions (bot R)).card * S.card := by
  rw [← card_product]
  apply card_bij (fun f _ => pair R f)
  · intro f h
    obtain ⟨h,m⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨member (complement R) h,m⟩
  · intro f hf g hg e
    exact c.inj (mem_filter.mp hf).1 (mem_filter.mp hg).1 e
  · rintro ⟨l,r⟩ h
    obtain ⟨hl,hr⟩ := mem_product.mp h
    obtain ⟨f,hf,eq⟩ := c.onto hl (valid hr)
    have h : restrict R f = r := congrArg Prod.snd eq
    exact ⟨f,mem_filter.mpr ⟨hf,h.symm ▸ hr⟩,eq⟩

lemma Cut.prob_eq (c : Cut R) (u v : top R) :
    prob (top R) u v = prob P u.val v.val := by
  have all := c.count _ (Subset.rfl : extensions (top R) ⊆ _)
  rw [filter_true_of_mem (fun f hf => member R hf)] at all
  have sub := c.count (before u v) (filter_subset _ _)
  have eq : ((extensions P).filter (fun f => restrict R f ∈ before u v)) = before u.val v.val := by
    ext f
    simp only [mem_filter,before,order]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,member R h.1,h.2⟩⟩
  rw [eq] at sub
  change ((before u v).card:ℚ)/(extensions (top R)).card =
    ((before u.val v.val).card:ℚ)/(extensions P).card
  rw [sub,all,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (by
    exact_mod_cast (extensions_pos (bot R)).ne')]

theorem Cut.inherit (c : Cut R) (b : AtMost P (1/3)) : AtMost (top R) (1/3) := by
  intro u v ne
  rw [c.prob_eq,c.prob_eq]
  exact b u.val v.val (fun q => ne (Subtype.ext q))

end
end Aigner.Factor
