module

public import ApplyCompare
public import PreprintProofs.Aigner.Blocks

@[expose] public section

/-! Section 3. There must be two distinct points of one kind
and at least one of the opposite kind. This part uses no bounds
on the mean ranks and no chosen labelling. -/
namespace Aigner.Runs
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {x y z : P}

def candidate (R : P → Prop) (c : P) (u : Subtype R) : Prop :=
  minimal u ∧ ¬ c < u.val

lemma candidate_exists {c : P} (h : 0 < total R c) : ∃ u, candidate R c u := by
  by_contra! no
  apply h.ne'
  apply sum_eq_zero
  intro g hg
  by_contra hn
  obtain ⟨i,hi,top⟩ := (run_spec c g 0).mp (Nat.pos_of_ne_zero hn)
  apply no i
  constructor
  · intro j lt
    have q := Fin.lt_def.mp (mem_extensions.mp hg lt)
    omega
  · exact fun lt => (top i lt).ne hi.symm

lemma different_kind (o : Opening x y z) (e : EqualStarts x y z)
    {u v : Rem x y z} (l : candidate (rest x y z) z u)
    (r : candidate (rest x y z) y v) : u ≠ v := by
  rintro rfl
  obtain ⟨a,b,c⟩ := u.property
  exact ((o.successors e _ a b).2 c).elim r.2 l.2

omit [Fintype P] in
lemma alone {c : P} {u : Subtype R} (h : candidate R c u)
    (none : ¬ ∃ v, candidate R c v ∧ v ≠ u) :
    ∀ i : Subtype R, minimal i → (¬ c < i.val ↔ i = u) := by
  intro i mi
  constructor
  · intro left
    by_contra n
    exact none ⟨i,⟨mi,left⟩,n⟩
  · rintro rfl
    exact h.2

theorem three_candidates (o : Opening x y z) (e : EqualStarts x y z)
    (b : AtMost P (1/3)) (pos : 0 < t x y z) :
    ∃ c d : P, ((c = z ∧ d = y) ∨ (c = y ∧ d = z)) ∧
      ∃ u v w : Rem x y z, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        candidate (rest x y z) c u ∧ candidate (rest x y z) c v ∧
        candidate (rest x y z) d w := by
  have gt : 0 < totalU x y z := by
    have h := mul_pos pos (show (0:ℚ) < (extensions (Rem x y z)).card from by
      exact_mod_cast extensions_pos _)
    rw [t_mul] at h
    exact_mod_cast h
  have gt' := gt.trans_eq (equal_runs o e)
  obtain ⟨u,hu⟩ := candidate_exists (R:=rest x y z) (c:=z) gt
  obtain ⟨v,hv⟩ := candidate_exists (R:=rest x y z) (c:=y) gt'
  have ne := different_kind o e hu hv
  by_cases a : ∃ w, candidate (rest x y z) z w ∧ w ≠ u
  · obtain ⟨w,hw,q⟩ := a
    exact ⟨z,y,.inl ⟨rfl,rfl⟩,w,u,v,q,different_kind o e hw hv,ne,hw,hu,hv⟩
  by_cases k : ∃ w, candidate (rest x y z) y w ∧ w ≠ v
  · obtain ⟨w,hw,q⟩ := k
    exact ⟨y,z,.inr ⟨rfl,rfl⟩,w,v,u,q,(different_kind o e hu hw).symm,ne.symm,hw,hv,hu⟩
  have uv := singleton_full o e (c:=z) (d:=y) (.inl ⟨rfl,rfl⟩) ne
    hu.1 hv.1 (alone hu a) hv.2
  have vu := singleton_full o e (c:=y) (d:=z) (.inr ⟨rfl,rfl⟩) ne.symm
    hv.1 hu.1 (alone hv k) hu.2
  exact ((lt_min uv vu).not_ge (b _ _ (fun h => ne (Subtype.ext h)))).elim

end Aigner.Runs
