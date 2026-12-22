module

public import ApplyIndicators

@[expose] public section

/-! The gap inequality for linear extension counts.
The prefix ends at v, the estimate applies at i, and u is a later
point with strict predecessors x and p. -/
namespace Aigner.Runs
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

lemma Early.comparison (a : Early x y z idx) (w v p : P) (h : idx v ≤ idx w) :
    prob P w p ≤ I idx (idx v) p + prob P v p := by
  rcases lt_or_eq_of_le h with lt|eq
  · have le : prob P w p ≤ I idx (idx v) p := by
      unfold prob I
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro f hf
      obtain ⟨m,l⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨m,w,lt,l⟩
    exact le.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  · obtain rfl := a.inj eq
    exact le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem Early.delayed (a : Early x y z idx) (o : Opening x y z)
    (i v : P) (lo : 7 ≤ idx i) (iv : idx i ≤ idx v) (hi : idx v ≤ 10)
    {u : Rem x y z} (future : idx v < idx u.val)
    {p : P} (d : ∀ w, w < u.val ↔ w = x ∨ w = p)
    {A : ℚ} (cases : (p = y ∧ A = 341/100) ∨ (p = z ∧ A = 362/100)) :
    meanRank i ≤ 7/10*idx i + A + 12*(I idx (idx v) p + prob P v p) := by
  have e := a.eq_start o
  have m : minimal u := by
    intro w lt
    rcases (d w.val).mp lt with l|l
    · exact w.property.1 l
    · exact cases.elim (fun h => w.property.2.1 (l.trans h.1))
        (fun h => w.property.2.2 (l.trans h.1))
  have sp : special x y z u := by
    rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .inl ⟨m,fun lt => ((d z).mp lt).elim o.xz.ne.symm o.yz.symm⟩
    · exact .inr ⟨m,fun lt => ((d y).mp lt).elim o.xy.symm o.yz⟩
  have params : ∃ K r : ℚ, Rank.Settings K A r ∧ M u.val ≤ K := by
    have ub := t_le_one o e
    obtain ⟨_,l,h⟩ := rank_bounds o e
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨8/3,16,.inl ⟨rfl,rfl,rfl⟩,?_⟩
      rw [mean_last_y o e d]
      linarith
    · refine ⟨10/3,17,.inr ⟨rfl,rfl,rfl⟩,?_⟩
      rw [mean_last_z o d]
      linarith
  obtain ⟨K,r,settings,mK⟩ := params
  obtain ⟨j,hj⟩ := a.prev u.val (by omega)
  let w : Rem x y z := ⟨j,a.into_rem (by omega)⟩
  have bw := special_B o e w sp
  have bound := bw.trans (Rank.exceptional_le (t_pos x y z) (t_le_one o e))
  have be : B j u.val ≤ I idx (idx v) p + prob P v p := by
    rw [show B j u.val = prob P j p from cmp_pred o e w d]
    exact a.comparison _ _ _ (by omega)
  have lower := a.shift j u.val hj ⟨x,(d x).mpr (.inl rfl)⟩ (fun lt => m w lt)
    (fun lt => by have := a.order _ _ lt; omega) bound
  have cp : 0 ≤ Rank.C (B j u.val) := by
    have h : B j u.val ≤ 1/3 := bound
    unfold Rank.C
    exact div_nonneg (by linarith) (by linarith)
  have ij : idx i ≤ idx j := by omega
  apply Rank.delayed_rank (A:=meanRank j) (h:=meanRank u.val) settings lo (iv.trans hi) ij
    (B_nonneg j _) be (a.disp i).2 (a.disp j).1
  · have h := a.span _ _ ij
    rw [Nat.cast_sub ij] at h
    exact h
  · linarith only [lower,mul_nonneg cp (add_nonneg (sub_nonneg.mpr mK) (B_nonneg j u.val))]
  · have upper := a.upper_gap sp mK
    rw [← hj,Nat.cast_add,Nat.cast_one] at upper
    linarith only [upper]

end Aigner.Runs
