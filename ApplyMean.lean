module

public import ApplyEarly

@[expose] public section

/-! Section 3, the lower bound on the actual run mean. The only
analytic assumptions are stated in Early. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

lemma B_nonneg (w u : P) : 0 ≤ B w u := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma Early.shift_bound (a : Early x y z idx) (o : Opening x y z) {w u : Rem x y z} (h : special x y z u)
    (prev : idx w.val+1 = idx u.val) (eight : 8 ≤ idx w.val)
    {A E : ℚ} (m : M u.val ≤ A) (ma : A ≤ 10/3)
    (le : B w.val u.val ≤ E) (eb : E ≤ 1/3) :
    meanRank w.val+1/3+Rank.C E*(meanRank w.val-A) ≤ meanRank u.val := by
  have n : ¬ w.val < u.val := fun lt => (h.elim And.left And.left : minimal u) w lt
  have k : ¬ u.val < w.val := fun lt => by have := a.order _ _ lt; omega
  have pred : x < u.val := (o.successors (a.eq_start o) _ u.property.1 u.property.2.1).1
  have bound := a.shift _ _ prev ⟨x,pred⟩ n k (le.trans eb)
  have cb := Rank.C_le le eb
  have cp : 0 ≤ Rank.C E := by
    unfold Rank.C
    exact div_nonneg (by linarith) (by linarith)
  have h8 : (8:ℚ) ≤ idx w.val := by exact_mod_cast eight
  have wt : A ≤ meanRank w.val := by
    have d := (a.disp w.val).1
    unfold Rank.D at d
    linarith
  have nm : 0 ≤ meanRank w.val - M u.val + B w.val u.val := by
    linarith only [m,wt,B_nonneg w.val u.val]
  linarith only [bound,mul_nonneg (sub_nonneg.mpr cb) nm,
    mul_nonneg cp (add_nonneg (sub_nonneg.mpr m) (B_nonneg w.val u.val))]

lemma Early.upper_gap (a : Early x y z idx) {u : Rem x y z} (h : special x y z u)
    {A : ℚ} (m : M u.val ≤ A) :
    meanRank u.val+Rank.a+Rank.b*(meanRank u.val-A) ≤ (idx u.val:ℚ)+1+Rank.D := by
  have p := a.next_cap h
  unfold Rank.b widthMean at p
  unfold Rank.b
  linarith only [p,m]

lemma Early.small_label (a : Early x y z idx) (o : Opening x y z)
    {u : Rem x y z} (h : special x y z u) (small : t x y z ≤ Rank.T) :
    idx u.val ≤ 18 := by
  by_cases q : idx u.val ≤ 18
  · exact q
  obtain ⟨w,pr⟩ := a.prev u.val (by omega)
  let v : Rem x y z := ⟨w,a.into_rem (by omega)⟩
  have e := a.eq_start o
  have m : M u.val ≤ Rank.meanBound Rank.T := by
    apply (special_M o e h).trans
    unfold Rank.meanBound
    linarith only [small]
  have l : B v.val u.val ≤ Rank.exceptional Rank.T := by
    apply (special_B o e v h).trans
    have tp := t_pos x y z
    unfold Rank.exceptional
    rw [div_le_div_iff₀ (by linarith : 0 < 3+3*t x y z)
      (by linarith : 0 < 3+3*Rank.T)]
    linarith only [small]
  have p := a.shift_bound (w:=v) o h pr (by change 8 ≤ idx w; omega) m
    (by decide +kernel) l (by decide +kernel)
  have low := (a.disp w).1
  have eq : (idx w:ℚ)+1 = idx u.val := by exact_mod_cast pr
  apply Rank.small_limit _ (a.upper_gap h m)
  change meanRank w+1/3+_ ≤ _ at p
  unfold Rank.C Rank.exceptional Rank.meanBound Rank.T at p ⊢
  linarith only [eq,p,low]

theorem Early.mean_gt (a : Early x y z idx) (o : Opening x y z)
    (b : AtMost P (1/3)) (pos : 0 < t x y z) : 7/100 < t x y z := by
  have e := a.eq_start o
  obtain ⟨c,d,k,u,v,_,ne,_,_,hu,hv,_⟩ := three_candidates o e b pos
  have ty : c = z ∨ c = y := k.imp And.left And.left
  have cap := pair_mass o e ty ne hu hv
  have lu : special x y z u := ty.elim (fun q => .inl (q ▸ hu)) (fun q => .inr (q ▸ hu))
  have lv : special x y z v := ty.elim (fun q => .inl (q ▸ hv)) (fun q => .inr (q ▸ hv))
  have diff : idx u.val ≠ idx v.val := a.inj.ne (fun eq => ne (Subtype.ext eq))
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact Rank.common_mean lt (lead_nn u) (lead_nn v) cap
      (a.mass_floor o lu) (a.mass_floor o lv) (a.small_label o lv)
  · rw [add_comm] at cap
    exact Rank.common_mean lt (lead_nn v) (lead_nn u) cap
      (a.mass_floor o lv) (a.mass_floor o lu) (a.small_label o lu)

end Aigner.Runs
