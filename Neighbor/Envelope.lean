module

public import Neighbor.Scalar

@[expose] public section

/-! Arithmetic of the separation bound for general posets. The two
probabilistic inequalities are hypotheses of the scalar theorem. -/
namespace Neighbor.Envelope
noncomputable section

def L (q : ℝ) := 2 - (1+q)^2/(2*(1-q))
def U (k : ℕ) (t : ℝ) := t*(1+1/t)^k
def V (k : ℕ) (t : ℝ) := U k t + (1+1/t)^(k-2)*(1+2/t)/2

def InRange (q : ℝ) : Prop :=
  1/3 ≤ q ∧ q ≤ 36111/100000 ∧ q^3-q^2+3*q ≤ 1

private theorem lift_bound {q u v : ℝ} (h : InRange q) (m : 9/2 ≤ u)
    (b : 551/1000 ≤ v - (36111/100000)*u) : L q ≤ v - q*u := by
  obtain ⟨lo,hi,_⟩ := h
  have p : 0 < 1-q := by linarith
  have step : L q ≤ 551/1000 + (36111/100000-q)*(9/2) := by
    unfold L
    field_simp
    nlinarith only [hi,sq_nonneg (36111/100000 - q)]
  apply step.trans
  linarith only [b,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr hi)]

private theorem small {q t : ℝ} (h : InRange q) (ht : 1 ≤ t) (m : t ≤ 2) :
    L q ≤ 2-q*U 2 t ∨ L q ≤ 2+1/2-q*V 2 t ∨ L q ≤ 3-q*U 3 t := by
  obtain ⟨qlo,qhi,cubic⟩ := h
  have p : 0 < 1-q := by linarith
  have r : 0 < q := by linarith
  have u : 0 < t := by linarith
  let a := 2*q/(1-q)
  let b := (1-q)/q
  have ap : 0 < a := by unfold a;positivity
  have bp : 0 < b := by unfold b;positivity
  have ab : a*b = 2 := by unfold a b;field_simp
  have ea : L q = 2-q*U 2 a := by unfold a L U;field_simp;ring
  have eb : L q ≤ 3-q*U 3 b := by
    unfold b L U
    field_simp
    linarith only [cubic]
  by_cases z : t ≤ a
  · left
    rw [ea]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ r.le
    unfold U
    field_simp
    have := one_le_mul_of_one_le_of_one_le ht (ht.trans z)
    linarith only [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr this)]
  right
  by_cases z' : t ≤ b
  · left
    have e : L q = 2+1/2-q*V 2 a := by
      unfold L V U a
      norm_num
      field_simp
      ring
    rw [e]
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ r.le
    unfold V U
    norm_num
    field_simp
    have ta : t*a ≤ 2 := by rw [←ab,mul_comm];exact mul_le_mul_of_nonneg_left z' ap.le
    linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge z)) (sub_nonneg.mpr ta)]
  right
  apply eb.trans
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ r.le
  have bt : b ≤ t := le_of_not_ge z'
  have r₁ : b*t ≤ 4 := by nlinarith only [mul_le_mul bt m u.le u.le,m]
  have r₂ : b*t ≤ b+t := by nlinarith [mul_le_mul_of_nonneg_left m bp.le]
  have use : b^2*t^2 ≤ 3*b*t + b+t := by
    linarith only [mul_le_mul_of_nonneg_left r₁ (mul_nonneg bp.le u.le),r₂]
  unfold U
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr bt) (sub_nonneg.mpr use)]

private def P (u i : ℝ) :=
  1+i*u+i*(i-1)*u^2/2+i*(i-1)*(i-2)*u^3/6+
    i*(i-1)*(i-2)*(i-3)*u^4/18

private theorem exponential (u : ℝ) (hu : 0 ≤ u) (n : ℕ) (h : (n:ℝ)*u ≤ 1) :
    (1+u)^n ≤ P u n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    push_cast at h ⊢
    have hh : (n:ℝ)*u ≤ 1 := by linarith
    have nn : 0 ≤ (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2) := by
      by_cases m : n ≤ 1
      · have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl|rfl <;> norm_num
      have p : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have r : 0 ≤ 1-((n:ℝ)-3)*u := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih hh) (by linarith : 0 ≤ 1+u)).trans
    unfold P
    linarith only [mul_nonneg (mul_nonneg nn (pow_nonneg hu 4)) r]

private theorem large {t : ℝ} (ht : 7 ≤ t) :
    ∃ k : ℕ, 3 ≤ k ∧ 551/1000 ≤ (k:ℝ) - (36111/100000)*U k t := by
  let k := ⌊t⌋₊+1
  have hp : 0 < t := by linarith
  have lo : (k:ℝ) ≤ t+1 := by unfold k;push_cast;linarith [Nat.floor_le hp.le]
  have hi : t < (k:ℝ) := by unfold k;push_cast;exact Nat.lt_floor_add_one _
  have s : 7 < k := by exact_mod_cast (ht.trans_lt hi)
  have p : (8:ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
  have kp := lt_trans hp hi
  refine ⟨k,by omega,?_⟩
  have m : U k t ≤ (k:ℝ) * (1+1/(k:ℝ))^k :=
    Neighbor.to_integer k hp lo hi.le
  have u := exponential (1/(k:ℝ)) (by positivity) k (by field_simp;exact le_rfl)
  have f := m.trans (mul_le_mul_of_nonneg_left u kp.le)
  suffices 551/1000 ≤ (k:ℝ) - 36111/100000 * ((k:ℝ)*P (1/k) k) from by
    linarith only [f,this]
  unfold P
  field_simp
  linarith only [p,sq_nonneg ((k:ℝ)-8),pow_nonneg (sub_nonneg.mpr p) 3]

private def Fits (t : ℝ) :=
  ∃ k : ℕ, 3 ≤ k ∧ (551/1000 ≤ (k:ℝ) - 36111/100000*U k t ∨
    k ≤ 4 ∧ 551/1000 ≤ (k:ℝ)+1/2 - 36111/100000*V k t)

set_option maxHeartbeats 1400000 in
private theorem medium {t : ℝ} (ht : 2 ≤ t) : Fits t := by
  have p : 0 < t := by linarith
  have a0 := ht
  by_cases b1 : t ≤ 11/5
  · refine ⟨3,by decide,Or.inl ?_⟩
    unfold U
    norm_num
    field_simp
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr a0) 0) (pow_nonneg (sub_nonneg.mpr b1) 3),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a0) 1) (pow_nonneg (sub_nonneg.mpr b1) 2),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a0) 2) (pow_nonneg (sub_nonneg.mpr b1) 1),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a0) 3) (pow_nonneg (sub_nonneg.mpr b1) 0)]
  have a1 : (11/5:ℝ) ≤ t := le_of_not_ge b1
  by_cases b2 : t ≤ 27/10
  · refine ⟨3,by decide,Or.inr ⟨by decide,?_⟩⟩
    unfold V U
    norm_num
    field_simp
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr a1) 0) (pow_nonneg (sub_nonneg.mpr b2) 3),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a1) 1) (pow_nonneg (sub_nonneg.mpr b2) 2),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a1) 2) (pow_nonneg (sub_nonneg.mpr b2) 1),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a1) 3) (pow_nonneg (sub_nonneg.mpr b2) 0)]
  have a2 : (27/10:ℝ) ≤ t := le_of_not_ge b2
  by_cases b3 : t ≤ 33/10
  · refine ⟨4,by decide,Or.inl ?_⟩
    unfold U
    norm_num
    field_simp
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr a2) 0) (pow_nonneg (sub_nonneg.mpr b3) 4),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a2) 1) (pow_nonneg (sub_nonneg.mpr b3) 3),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a2) 2) (pow_nonneg (sub_nonneg.mpr b3) 2),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a2) 3) (pow_nonneg (sub_nonneg.mpr b3) 1),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a2) 4) (pow_nonneg (sub_nonneg.mpr b3) 0)]
  have a3 : (33/10:ℝ) ≤ t := le_of_not_ge b3
  by_cases b4 : t ≤ 37/10
  · refine ⟨4,by decide,Or.inr ⟨by decide,?_⟩⟩
    unfold V U
    norm_num
    field_simp
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr a3) 0) (pow_nonneg (sub_nonneg.mpr b4) 4),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a3) 1) (pow_nonneg (sub_nonneg.mpr b4) 3),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a3) 2) (pow_nonneg (sub_nonneg.mpr b4) 2),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a3) 3) (pow_nonneg (sub_nonneg.mpr b4) 1),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a3) 4) (pow_nonneg (sub_nonneg.mpr b4) 0)]
  have a4 : (37/10:ℝ) ≤ t := le_of_not_ge b4
  by_cases b5 : t ≤ 9/2
  · refine ⟨5,by decide,Or.inl ?_⟩
    unfold U
    norm_num
    field_simp
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr a4) 0) (pow_nonneg (sub_nonneg.mpr b5) 5),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a4) 1) (pow_nonneg (sub_nonneg.mpr b5) 4),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a4) 2) (pow_nonneg (sub_nonneg.mpr b5) 3),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a4) 3) (pow_nonneg (sub_nonneg.mpr b5) 2),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a4) 4) (pow_nonneg (sub_nonneg.mpr b5) 1),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a4) 5) (pow_nonneg (sub_nonneg.mpr b5) 0)]
  have a5 : (9/2:ℝ) ≤ t := le_of_not_ge b5
  by_cases b6 : t ≤ 11/2
  · refine ⟨6,by decide,Or.inl ?_⟩
    unfold U
    norm_num
    field_simp
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr a5) 0) (pow_nonneg (sub_nonneg.mpr b6) 6),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a5) 1) (pow_nonneg (sub_nonneg.mpr b6) 5),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a5) 2) (pow_nonneg (sub_nonneg.mpr b6) 4),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a5) 3) (pow_nonneg (sub_nonneg.mpr b6) 3),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a5) 4) (pow_nonneg (sub_nonneg.mpr b6) 2),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a5) 5) (pow_nonneg (sub_nonneg.mpr b6) 1),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a5) 6) (pow_nonneg (sub_nonneg.mpr b6) 0)]
  have a6 : (11/2:ℝ) ≤ t := le_of_not_ge b6
  by_cases b7 : t ≤ 7
  · refine ⟨7,by decide,Or.inl ?_⟩
    unfold U
    norm_num
    field_simp
    linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr a6) 0) (pow_nonneg (sub_nonneg.mpr b7) 7),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a6) 1) (pow_nonneg (sub_nonneg.mpr b7) 6),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a6) 2) (pow_nonneg (sub_nonneg.mpr b7) 5),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a6) 3) (pow_nonneg (sub_nonneg.mpr b7) 4),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a6) 4) (pow_nonneg (sub_nonneg.mpr b7) 3),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a6) 5) (pow_nonneg (sub_nonneg.mpr b7) 2),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a6) 6) (pow_nonneg (sub_nonneg.mpr b7) 1),
      mul_nonneg (pow_nonneg (sub_nonneg.mpr a6) 7) (pow_nonneg (sub_nonneg.mpr b7) 0)]
  have a7 : (7:ℝ) ≤ t := le_of_not_ge b7
  obtain ⟨k,hk,u⟩ := large a7
  exact ⟨k,hk,.inl u⟩

/-- Scalar minimization over the entire range, including the unbounded tail. -/
theorem optimize {q t d : ℝ} (hq : InRange q) (ht : 1 ≤ t)
    (basic : ∀ k : ℕ, 2 ≤ k → (k:ℝ)-q*U k t ≤ d)
    (extra : ∀ k : ℕ, 2 ≤ k → k ≤ 4 → (k:ℝ)+1/2-q*V k t ≤ d) :
    L q ≤ d := by
  by_cases low : t ≤ 2
  · rcases small hq ht low with s|s|s
    · exact s.trans (by simpa only [Nat.cast_ofNat] using basic 2 (by decide))
    · exact s.trans (by simpa only [Nat.cast_ofNat] using extra 2 (by decide) (by decide))
    · exact s.trans (by simpa only [Nat.cast_ofNat] using basic 3 (by decide))
  have p : 0 < t := by linarith
  obtain ⟨k,m,u⟩ := medium (le_of_not_ge low)
  have z : (3:ℝ) ≤ k := by exact_mod_cast m
  have w : 9/2 ≤ U k t := by
    have r := one_add_mul_le_pow (by linarith [show 0 < (1:ℝ)/t by positivity] : -2 ≤ 1/t) k
    unfold U
    apply le_trans _ (mul_le_mul_of_nonneg_left r p.le)
    field_simp
    linarith
  rcases u with h|h
  · exact (lift_bound hq w h).trans (basic _ (by omega))
  · have v : 9/2 ≤ V k t := by
      apply w.trans
      exact le_add_of_nonneg_right (by positivity)
    exact (lift_bound hq v h.2).trans (extra _ (by omega) h.1)

theorem tolerance : L (167/500) / 2 = 221111/666000 := by norm_num [L]

end
end Neighbor.Envelope

