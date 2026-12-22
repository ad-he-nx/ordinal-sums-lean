module

public import ApplyMean
public import PreprintProofs.Aigner.SurvivalEnd

@[expose] public section

/-! Obtain each transition in the rational pruning test from the
actual labelling and the early-prefix inequalities. -/
namespace Aigner.Runs
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

lemma Early.all_above (a : Early x y z idx) (u : Rem x y z)
    (earliest : ∀ i : Rem x y z, special x y z i → idx u.val < idx i.val) :
    y < u.val ∧ z < u.val := by
  let S := univ.filter (fun v : Rem x y z => v ≤ u)
  have ne : S.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  obtain ⟨v,hv,m⟩ := S.exists_min_image (fun w => idx w.val) ne
  have vu := (mem_filter.mp hv).2
  have mi : minimal v := by
    intro w lt
    have le := m w (mem_filter.mpr ⟨mem_univ _,lt.le.trans vu⟩)
    exact (a.order w.val v.val lt).not_ge le
  have n : ¬ special x y z v := by
    intro h
    exact (earliest v h).not_ge (m u (mem_filter.mpr ⟨mem_univ _,le_rfl⟩))
  have p : y < v.val := by
    by_contra q
    exact n (.inr ⟨mi,q⟩)
  have r : z < v.val := by
    by_contra q
    exact n (.inl ⟨mi,q⟩)
  exact ⟨p.trans_le vu,r.trans_le vu⟩

lemma B_zero (o : Opening x y z) (e : EqualStarts x y z)
    {w u : Rem x y z} (h : special x y z u) (l : y < w.val ∧ z < w.val) :
    B w.val u.val = 0 := by
  rcases mask_of o e h with a|a
  · rw [cmp_pred o e w a]; exact prob_reverse l.1.le
  · rw [cmp_pred o e w a]; exact prob_reverse l.2.le

lemma Early.back (a : Early x y z idx) (u : Rem x y z) (lt : 8 < idx u.val) :
    ∃ w : Rem x y z, idx w.val + 1 = idx u.val := by
  obtain ⟨w,pr⟩ := a.prev u.val (by omega)
  exact ⟨⟨w,a.into_rem (by omega)⟩,pr⟩

lemma Early.transition (a : Early x y z idx) (o : Opening x y z)
    {p w u : Rem x y z} (h : special x y z u) (pr : idx w.val+1 = idx u.val)
    (start : 8 ≤ idx p.val) (lt : idx p.val < idx u.val)
    (priorCase : 8 < idx p.val → special x y z p)
    (firstCase : idx p.val = 8 → ∀ i : Rem x y z, special x y z i → idx u.val ≤ idx i.val) :
    Rank.Transition (Rank.meanBound (t x y z)) (Rank.exceptional (t x y z))
      (idx p.val) (idx u.val) (meanRank p.val) (meanRank u.val) (meanRank w.val) := by
  have e := a.eq_start o
  have tp := t_pos x y z
  have ub := t_le_one o e
  have m := special_M o e h
  have cap : Rank.meanBound (t x y z) ≤ 10/3 := by
    unfold Rank.meanBound; linarith
  have j : idx u.val-1 = idx w.val := by omega
  have j' : idx u.val-1-idx p.val = idx w.val-idx p.val := by omega
  refine ⟨?_,?_,?_,(a.disp _).1,?_,?_,a.upper_gap h m⟩
  · rw [j]; exact (a.disp _).1
  · rw [j']; exact a.span _ _ (by omega)
  · intro l s
    have hp := priorCase l
    obtain ⟨v,q⟩ := a.next p hp
    have step := (a.adjacent q.symm).1
    have span := a.span v w.val (by omega)
    rw [show idx u.val-1-idx p.val-1 = idx w.val-idx v by omega]
    have pm := special_M o e hp
    unfold widthMean Rank.b at step
    unfold Rank.b
    linarith only [step,span,pm]
  · have step := (a.adjacent pr).2
    unfold widthMean Rank.b at step
    unfold Rank.b
    linarith only [step,m]
  · apply a.shift_bound o h pr (by omega) m cap
    · split
      next eq =>
        have all := a.all_above w (fun i v => by have := firstCase eq i v; omega)
        exact (B_zero o e h all).le
      next => exact special_B o e w h
    · split
      · norm_num
      · exact Rank.exceptional_le tp ub

end Aigner.Runs
