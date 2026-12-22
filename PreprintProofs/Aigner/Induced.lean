module

public import PreprintProofs.Aigner.Extract

@[expose] public section

/-! Cardinality of a fiber over one specified order on the remainder.
Ranks have no missing values, so their induced strict order determines
the rank function uniquely. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {a b c : P}

def Induces (f : Ranks P) (g : Ranks (Subtype R)) : Prop :=
  ∀ u v : Subtype R, g u < g v ↔ f u.val < f v.val

omit [PartialOrder P] in
lemma Placed.induces {f : Ranks P} {g : Ranks (Subtype R)} {j : Slot R}
    (p : Placed f g a b c j) : Induces f g := by
  intro u v
  rw [Fin.lt_def,Fin.lt_def,p.rest,p.rest,Nat.add_lt_add_iff_right,
    (skip_mono j.val).lt_iff_lt]

lemma compare_ranks {S : Type} [Fintype S] (p q : Ranks S)
    (h : ∀ u v, q u < q v → p u < p v) (u : S) : p u ≤ q u := by
  by_contra! contra
  let T := Finset.univ.filter fun v => q v < p v
  have ne : T.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,contra⟩⟩
  obtain ⟨v,hv,m⟩ := T.exists_max_image p ne
  let w := q.symm (p v)
  have he : q w = p v := q.apply_symm_apply _
  have lt : p v < p w := h _ _ ((Finset.mem_filter.mp hv).2.trans_eq he.symm)
  exact lt.not_ge (m w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans_lt lt⟩))

omit [PartialOrder P] in
lemma Induces.unique {f : Ranks P} {g k : Ranks (Subtype R)}
    (p : Induces f g) (q : Induces f k) : g = k := by
  ext u
  have a := compare_ranks g k (fun x y h => (p x y).mpr ((q x y).mp h)) u
  have b := compare_ranks k g (fun x y h => (q x y).mpr ((p x y).mp h)) u
  rw [le_antisymm a b]

/-- Pull a statistic on the remainder back to ranks on the full poset.
This specializes to counting indicators and to rank moments. -/
theorem Frame.fiber (h : Frame R a b c) {g : Ranks (Subtype R)}
    (hg : g ∈ extensions (Subtype R)) :
    ((starts a b).filter (fun f => Induces f g)).card = 1+run c g := by
  have eq := h.total (fun f => if Induces f g then (1:ℕ) else 0)
    (fun k _ => if k = g then 1 else 0)
    (by
      intro f k j p
      have iff : Induces f g ↔ k = g :=
        ⟨p.induces.unique,fun e => e ▸ p.induces⟩
      simp only [iff])
  rw [← Finset.sum_filter,Finset.sum_eq_single_of_mem g hg] at eq
  · simpa only [ite_true,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_slots] using eq
  · intro k _ ne
    simp [ne]

end Aigner.Runs
