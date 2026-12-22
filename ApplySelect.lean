module

public import ApplyTransition

@[expose] public section

/-! Selection of the first three labels and indexing of the actual
mean ranks for the numerical test. -/
namespace Aigner.Runs
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

def indexedRank (idx : P → ℕ) (k : ℕ) :=
  ∑ v : P, if idx v = k then meanRank v else 0

lemma Early.at_label (a : Early x y z idx) (u : P) :
    indexedRank idx (idx u) = meanRank u := by
  simp [indexedRank,a.inj.eq_iff]

lemma Early.reach_label (a : Early x y z idx) {k : ℕ} (u : P)
    (lo : 4 ≤ k) (hi : k ≤ idx u) :
    ∃ v : Rem x y z, idx v.val = k := by
  suffices q : ∀ n : ℕ, ∀ b : P, idx b = k+n → ∃ v : Rem x y z, idx v.val = k from
    q (idx u-k) u (by omega)
  intro n
  induction n with
  | zero =>
    intro b hb
    exact ⟨⟨b,a.into_rem (by omega)⟩,by change idx b = k; omega⟩
  | succ n ih =>
    intro b hb
    obtain ⟨c,hc⟩ := a.prev b (by omega)
    exact ih c (by omega)

lemma Early.three (a : Early x y z idx) (o : Opening x y z) (b : AtMost P (1/3))
    (p : 0 < t x y z) :
    ∃ u v w : Rem x y z, special x y z u ∧ special x y z v ∧ special x y z w ∧
      idx u.val < idx v.val ∧ idx v.val < idx w.val ∧
      ∀ i : Rem x y z, special x y z i → idx u.val ≤ idx i.val := by
  obtain ⟨c,d,tags,l,m,n,dlm,dln,dmn,hl,hm,hn⟩ := three_candidates o (a.eq_start o) b p
  let S := univ.filter (special x y z)
  have size : 3 ≤ S.card := by
    have sub : ({l,m,n} : Finset (Rem x y z)) ⊆ S := by
      intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [mem_insert,mem_singleton] at hi
      have useC (v : Rem x y z) (q : candidate (rest x y z) c v) : special x y z v :=
        tags.elim (fun h => .inl (h.1 ▸ q)) (fun h => .inr (h.1 ▸ q))
      have useD : special x y z n :=
        tags.elim (fun h => .inr (h.2 ▸ hn)) (fun h => .inl (h.2 ▸ hn))
      rcases hi with rfl|rfl|rfl
      · exact useC _ hl
      · exact useC _ hm
      · exact useD
    have l := card_le_card sub
    simpa [dlm,dln,dmn] using l
  let label := fun v : Rem x y z => idx v.val
  obtain ⟨u,hu,low⟩ := S.exists_min_image label (card_pos.mp (by omega))
  have s1 := card_erase_of_mem hu
  obtain ⟨v,hv,mid⟩ := (S.erase u).exists_min_image label (card_pos.mp (by omega))
  have s2 := card_erase_of_mem hv
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((S.erase u).erase v).card by omega)
  obtain ⟨vu,mv⟩ := mem_erase.mp hv
  obtain ⟨wv,mw⟩ := mem_erase.mp hw
  refine ⟨u,v,w,(mem_filter.mp hu).2,(mem_filter.mp mv).2,
    (mem_filter.mp (mem_erase.mp mw).2).2,?_,?_,?_⟩
  · exact lt_of_le_of_ne (low _ mv) (a.inj.ne (fun k => vu (Subtype.ext k.symm)))
  · exact lt_of_le_of_ne (mid _ mw) (a.inj.ne (fun k => wv (Subtype.ext k.symm)))
  · exact fun i h => low i (mem_filter.mpr ⟨mem_univ _,h⟩)

lemma Early.common (a : Early x y z idx) (o : Opening x y z)
    {u v w : Rem x y z} (l : special x y z u) (m : special x y z v) (n : special x y z w)
    (uv : idx u.val < idx v.val) (vw : idx v.val < idx w.val)
    (low : ∀ i : Rem x y z, special x y z i → idx u.val ≤ idx i.val) (big : 8 < idx u.val) :
    Rank.Common (t x y z) (idx u.val) (idx v.val) (idx w.val) (indexedRank idx) := by
  obtain ⟨q,hq⟩ := a.reach_label (k:=8) u.val (by decide) big.le
  obtain ⟨i,hi⟩ := a.back u big
  obtain ⟨j,hj⟩ := a.back v (big.trans uv)
  obtain ⟨k,hk⟩ := a.back w (big.trans (uv.trans vw))
  have one := a.transition o (p:=q) l hi hq.ge (by omega) (by intro; omega) (fun _ => low)
  have two := a.transition o (p:=u) m hj big.le uv (fun _ => l) (by intro; omega)
  have three := a.transition o (p:=v) n hk (big.trans uv).le vw (fun _ => m) (by intro; omega)
  rw [hq] at one
  unfold Rank.Common
  dsimp only
  rw [show idx u.val-1 = idx i.val by omega,show idx v.val-1 = idx j.val by omega,
    show idx w.val-1 = idx k.val by omega,← hq]
  simp only [a.at_label]
  rw [hq]
  exact ⟨one,two,three⟩

end
end Aigner.Runs
