module

public import ApplyScoreTerms
public import PreprintProofs.Aigner.Pruning

@[expose] public section

/-! Exterior orders for the score argument. We forget the named points
from each linear extension and count each distinct outside order once.
The observations are cumulative unions of named predecessor ideals. -/
namespace Aigner.Runs
open Prefix Observations Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}
  {n : ℕ} {d : Masks}

noncomputable def outsideList (idx : P → ℕ) (n : ℕ) (f : Ranks P) :=
  (List.ofFn f.symm).filter (fun v => decide (n < idx v))

noncomputable def exteriors (idx : P → ℕ) (n : ℕ) :=
  (extensions P).image (outsideList idx n)

noncomputable def required (idx : P → ℕ) (n : ℕ) (v : P) : State n :=
  univ.filter fun i => ∃ u, idx u = i.val + 1 ∧ u < v

noncomputable def history (idx : P → ℕ) (n : ℕ) : State n → List P → List (State n)
  | _, [] => []
  | U, v :: vs =>
    let W := U ∪ required idx n v
    W :: history idx n W vs

def begins (U : State n) : Prop :=
  (∃ i ∈ U, i.val = 0) ∧ (∃ i ∈ U, i.val = 1 ∨ i.val = 2)

/-- The structural part of a row, separate from the numerical weights. -/
structure Fits (d : Masks) (l : Label) (s : Row d.length) : Prop where
  pred : ∀ i j, j ∈ s.pred i ↔ (d[i.val]).testBit j.val = true
  first : ∀ U, begins U → s.first U
  horizon : s.horizon = l.horizon

lemma Early.required_ideal (a : Early x y z idx) (hd : Realizes idx d)
    {l : Label} {s : Row d.length} (fit : Fits d l s) (v : P) :
    s.ideal (required idx d.length v) := by
  intro i hi j hj
  obtain ⟨_,u,hu,uv⟩ := mem_filter.mp hi
  obtain ⟨w,hw,showw⟩ := hd _ _ (List.getElem?_eq_getElem i.isLt)
  obtain rfl := a.inj (hw.trans hu.symm)
  obtain ⟨p,hp,pw⟩ := (showw j.val).mp ((fit.pred i j).mp hj)
  exact mem_filter.mpr ⟨mem_univ _,p,hp,pw.trans uv⟩

lemma Early.history_legal (a : Early x y z idx) (o : Opening x y z)
    (hd : Realizes idx d) (len : 4 ≤ d.length) {l : Label}
    {s : Row d.length} (fit : Fits d l s) (vs : List P)
    (ext : ∀ v ∈ vs, d.length < idx v) (k : ℕ) (U : State d.length) (ok : s.ideal U) :
    s.legal k U (history idx d.length U vs) := by
  induction vs generalizing k U with
  | nil => simp [history,Row.legal]
  | cons v vs ih =>
    let W := U ∪ required idx d.length v
    have ideal : s.ideal W := by
      intro i hi j hj
      rcases mem_union.mp hi with h|h
      · exact mem_union_left _ (ok i h hj)
      · exact mem_union_right _ (a.required_ideal hd fit v i h hj)
    rw [history,Row.legal]
    refine ⟨⟨ideal,subset_union_left,fun _ => fit.first W ?_⟩,
      ih (fun u h => ext u (List.mem_cons_of_mem _ h)) _ W ideal⟩
    have hv := ext v (List.mem_cons_self ..)
    obtain ⟨vx,vy,vz⟩ := a.into_rem (u:=v) (by omega)
    obtain ⟨xv,more⟩ := o.successors (a.eq_start o) v vx vy
    have mark (u : P) (lt : u < v) (hi : idx u ≤ d.length) :
        ∃ i ∈ W, i.val + 1 = idx u := by
      have := a.pos u
      exact ⟨⟨idx u-1,by omega⟩,mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,u,by dsimp; omega,lt⟩),by dsimp; omega⟩
    obtain ⟨e,f,g⟩ := a.start
    obtain ⟨i,hi,qi⟩ := mark x xv (by omega)
    refine ⟨⟨i,hi,by omega⟩,?_⟩
    rcases more vz with yv|zv
    · obtain ⟨j,hj,qj⟩ := mark y yv (by omega)
      exact ⟨j,hj,.inl (by omega)⟩
    · obtain ⟨j,hj,qj⟩ := mark z zv (by omega)
      exact ⟨j,hj,.inr (by omega)⟩

noncomputable def totalScore (idx : P → ℕ) (s : Row n) :=
  ∑ vs ∈ exteriors idx n, ((s.strings (history idx n ∅ vs)).map Prod.snd).sum

theorem Early.positive_total (a : Early x y z idx) (o : Opening x y z)
    (hd : Realizes idx d) (len : 4 ≤ d.length) {l : Label}
    {s : Row d.length} (fit : Fits d l s) (chk : s.check s.horizon 0 ∅ s.initial) :
    0 < totalScore idx s := by
  apply sum_pos
  · intro vs h
    apply Row.positive chk
    apply a.history_legal o hd len fit
    · obtain ⟨f,_,rfl⟩ := mem_image.mp h
      intro v hv
      exact of_decide_eq_true (List.mem_filter.mp hv).2
    · intro i hi
      simp at hi
  · exact (card_pos.mp (extensions_pos P)).image (outsideList idx d.length)

end Aigner.Runs
