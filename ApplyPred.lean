module

public import ApplyLate
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! The quantities T, M and B in §2. The last-rank identities
for masks 3 and 5 are proved against the predecessor relation. -/
namespace Aigner.Runs
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
noncomputable section

def predLast (u : P) (f : Ranks P) :=
  (univ.filter fun a => a < u).sup fun a => rank a f
def M (u : P) : ℚ := (↑(∑ f ∈ extensions P, predLast u f):ℚ)/(extensions P).card
def B (w u : P) : ℚ := (((extensions P).filter (fun f => rank w f < predLast u f)).card:ℚ) /
  (extensions P).card
def special (x y z : P) (u : Rem x y z) :=
  candidate (rest x y z) z u ∨ candidate (rest x y z) y u

lemma mask_of (o : Opening x y z) (e : EqualStarts x y z) {u : Rem x y z}
    (h : special x y z u) :
    (∀ a, a < u.val ↔ a = x ∨ a = y) ∨ (∀ a, a < u.val ↔ a = x ∨ a = z) := by
  obtain ⟨ox,oy,oz⟩ := u.property
  obtain ⟨l,r⟩ := o.successors e _ ox oy
  rcases h with ⟨m,n⟩|⟨m,n⟩
  · have ly := (r oz).resolve_right n
    left
    intro a
    refine ⟨fun ha => ?_,fun k => k.elim (fun q => q.symm ▸ l) (fun q => q.symm ▸ ly)⟩
    by_contra! h
    exact m ⟨a,h.1,h.2,fun eq => n (eq ▸ ha)⟩ ha
  · have lz := (r oz).resolve_left n
    right
    intro a
    refine ⟨fun ha => ?_,fun k => k.elim (fun q => q.symm ▸ l) (fun q => q.symm ▸ lz)⟩
    by_contra! h
    exact m ⟨a,h.1,fun eq => n (eq ▸ ha),h.2⟩ ha

lemma last_pair {u p : P} (d : ∀ a, a < u ↔ a = x ∨ a = p) (f : Ranks P) :
    predLast u f = max (rank x f) (rank p f) := by
  have eq : univ.filter (fun a => a < u) = {x,p} := by
    ext a
    simp [d]
  simp [predLast,eq]

lemma mean_last_y (o : Opening x y z) (e : EqualStarts x y z)
    {u : P} (d : ∀ a, a < u ↔ a = x ∨ a = y) : M u = meanRank y + 1/3 := by
  have eq (f) (hf : f ∈ extensions P) :
      predLast u f = rank y f + if f y < f x then (1:ℕ) else 0 := by
    rw [last_pair d]
    split
    next h =>
      have m := mem_starts.mp (show f ∈ starts y x by
        rw [eq21 o e]
        exact mem_filter.mpr ⟨hf,h⟩)
      simp [rank,m.2.1,m.2.2]
    next h =>
      have le := Fin.le_def.mp (le_of_not_gt h)
      unfold rank
      omega
  unfold M
  rw [sum_congr rfl eq,sum_add_distrib,sum_boole]
  push_cast
  rw [add_div,← e.two,← Nat.cast_sum]
  rfl

lemma mean_last_z (o : Opening x y z) {u : P}
    (d : ∀ a, a < u ↔ a = x ∨ a = z) : M u = meanRank z := by
  have eq (f) (hf : f ∈ extensions P) : predLast u f = rank z f := by
    rw [last_pair d]
    exact max_eq_right (Nat.add_le_add_right (Fin.lt_def.mp (mem_extensions.mp hf o.xz)).le 1)
  unfold M
  rw [sum_congr rfl eq]
  rfl

lemma special_M (o : Opening x y z) (e : EqualStarts x y z)
    {u : Rem x y z} (h : special x y z u) : M u.val ≤ Rank.meanBound (t x y z) := by
  obtain ⟨_,m,n⟩ := rank_bounds o e
  unfold Rank.meanBound
  rcases mask_of o e h with a|a
  · rw [mean_last_y o e a]
    linarith only [m,t_pos x y z]
  · rw [mean_last_z o a]
    exact n

lemma cmp_pred (o : Opening x y z) (e : EqualStarts x y z)
    (w : Rem x y z) {u p : P} (d : ∀ a, a < u ↔ a = x ∨ a = p) :
    B w.val u = prob P w.val p := by
  have lt := (o.successors e _ w.property.1 w.property.2.1).1
  unfold B prob
  congr 3
  ext f
  simp only [mem_filter]
  apply and_congr_right
  intro hf
  have l := Fin.lt_def.mp (mem_extensions.mp hf lt)
  rw [last_pair d,Fin.lt_def]
  unfold rank
  omega

lemma special_B (o : Opening x y z) (e : EqualStarts x y z)
    (w : Rem x y z) {u : Rem x y z} (h : special x y z u) :
    B w.val u.val ≤ Rank.exceptional (t x y z) := by
  rcases mask_of o e h with a|a
  · rw [cmp_pred o e w a]
    apply (cmp_late o e w y).trans
    rw [(delay_prob o e).1]
    have p := t_pos x y z
    unfold Rank.runRatio Rank.exceptional
    have q : 0 < 3+3*t x y z := by linarith
    have l : 0 < 1+t x y z := by linarith
    field_simp
    linarith
  · rw [cmp_pred o e w a,← (delay_prob o e).2]
    exact cmp_late o e w z

end
end Aigner.Runs
