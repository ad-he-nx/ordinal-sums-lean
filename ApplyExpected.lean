module

public import ApplyData
public import ApplyExterior

@[expose] public section

/-! Section 5. Every allowed weighted sum has nonpositive expectation.
The constructors retain the rank derivation and the test for each tail.
The conclusions are about uniform averages over actual linear extensions. -/
namespace Aigner.Runs
open Prefix Observations Finset Tails
open scoped Classical
noncomputable section
namespace Scores

variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
  {idx : P → ℕ} {d : Masks} {q : ℕ}

def avg (F : Ranks P → ℚ) := (∑ f ∈ extensions P, F f)/(extensions P).card

def event (B : Ranks P → Prop) [DecidablePred B] (f : Ranks P) : ℚ := if B f then 1 else 0
def place (u : P) (f : Ranks P) : ℚ := rank u f
def crosses (u v : P) := event (fun f => f v < f u)
def late (idx : P → ℕ) (n : ℕ) (p : P) :=
  event (fun f => ∃ v, n < idx v ∧ f v < f p)

@[simp] lemma avg_const (c : ℚ) : avg (P:=P) (fun _ => c) = c := by
  have pos : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  simp only [avg,sum_const,nsmul_eq_mul]
  exact (div_eq_iff pos.ne').mpr (mul_comm ..)

lemma avg_add (F G : Ranks P → ℚ) :
    avg (fun f => F f + G f) = avg F + avg G := by
  rw [avg,sum_add_distrib,add_div]; rfl

lemma avg_sub (F G : Ranks P → ℚ) :
    avg (fun f => F f - G f) = avg F - avg G := by
  rw [avg,sum_sub_distrib,sub_div]; rfl

lemma avg_mul (c : ℚ) (F : Ranks P → ℚ) :
    avg (fun f => c * F f) = c * avg F := by
  rw [avg,← Finset.mul_sum,mul_div_assoc]; rfl

lemma avg_event (B : Ranks P → Prop) [DecidablePred B] :
    avg (event B) = (((extensions P).filter B).card:ℚ)/(extensions P).card := by
  simp only [avg,event,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma avg_place (u : P) : avg (place u) = meanRank u := by
  simp only [avg,place,meanRank,mass,Nat.cast_sum]

lemma avg_cross (u v : P) : avg (crosses u v) = prob P v u :=
  avg_event (fun f => f v < f u)

lemma avg_late (idx : P → ℕ) (n : ℕ) (p : P) :
    avg (late idx n p) = I idx n p := avg_event (fun f => ∃ v, n < idx v ∧ f v < f p)

/-- The marked delay comparison in equation (5). -/
def delay (idx : P → ℕ) (n : ℕ) (u v p : P) (K : ℚ) (f : Ranks P) :=
  place u f - (7/10*idx u + K + 12*(late idx n p f + crosses p v f))

lemma avg_delay {u v p : P} {K : ℚ} {n : ℕ} (e : Term idx n p K)
    (lo : 7 ≤ idx u) (hi : idx u ≤ idx v) (last : idx v = n) :
    avg (delay idx n u v p K) ≤ 0 := by
  unfold delay
  rw [avg_sub,avg_add,avg_mul,avg_add (late idx n p),avg_late,avg_cross,avg_place,avg_const]
  exact sub_nonpos.mpr (e u v lo hi last)

/-- An unscaled score expressed in the basis used in the paper. -/
inductive Weighted (x y z : P) (idx : P → ℕ) (d : Masks) (q : ℕ) :
    (Ranks P → ℚ) → Prop
  | zero : Weighted x y z idx d q (fun _ => 0)
  | add {F G} : Weighted x y z idx d q F → Weighted x y z idx d q G →
      Weighted x y z idx d q (fun f => F f + G f)
  | scale {F} (a : ℕ) : Weighted x y z idx d q F → Weighted x y z idx d q (fun f => a * F f)
  | bound (u : P) (i b : ℕ) (path : List ℕ) : idx u = i+1 → derive d i path = some b →
      Weighted x y z idx d q (fun f => place u f - (b:ℚ)/1000)
  | invert (u v : P) : idx u < idx v →
      Weighted x y z idx d q (fun f => crosses u v f - 1/3)
  | reverse₁ : Weighted x y z idx d q (fun f => 1/3 - crosses x y f)
  | reverse₂ : Weighted x y z idx d q (fun f => 1/3 - crosses y z f)
  | two : q = 2 → Weighted x y z idx d q (fun f => 65/3000 - late idx d.length y f)
  | four : q = 4 → Weighted x y z idx d q (fun f => 130/3000 - late idx d.length z f)
  | three (u v : P) : q = 3 → 7 ≤ idx u → idx u ≤ idx v → idx v = d.length →
      Weighted x y z idx d q (delay idx d.length u v y (341/100))
  | five (u v : P) : q = 5 → 7 ≤ idx u → idx u ≤ idx v → idx v = d.length →
      Weighted x y z idx d q (delay idx d.length u v z (362/100))
  | tail (u : P) (t : Test) (w : Witness) : (t,w) ∈ tests.zip witnesses →
      w.d = d → idx u = t.label → Weighted x y z idx d q
        (fun f => event (fun g => rank u g > w.horizon + 1 + t.column) f - (t.p:ℚ)/1000000)

set_option maxHeartbeats 800000 in
theorem Weighted.nonpos (lc : RankLC P) (a : Early x y z idx) (o : Opening x y z)
    (hd : Realizes idx d) (e : Extras idx y z d.length q)
    {F : Ranks P → ℚ} (h : Weighted x y z idx d q F) : avg F ≤ 0 := by
  induction h with
  | zero => rw [avg_const]
  | add _ _ h g => rw [avg_add]; exact add_nonpos h g
  | scale c _ h => rw [avg_mul]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
  | bound u i b path eq der =>
    rw [avg_sub,avg_place,avg_const]
    linarith only [a.derive_cap o hd eq der]
  | invert u v lt =>
    rw [avg_sub,avg_cross,avg_const]
    exact sub_nonpos.mpr (a.inv u v lt)
  | reverse₁ => rw [avg_sub,avg_cross,avg_const,(a.eq_start o).two,sub_self]
  | reverse₂ => rw [avg_sub,avg_cross,avg_const,(a.eq_start o).oneThree,sub_self]
  | two h => rw [avg_sub,avg_late,avg_const]; exact sub_nonpos.mpr (e.two h)
  | four h => rw [avg_sub,avg_late,avg_const]; exact sub_nonpos.mpr (e.four h)
  | three u v h lo hi last => exact avg_delay (e.three h) lo hi last
  | five u v h lo hi last => exact avg_delay (e.five h) lo hi last
  | tail u t w mem eq lbl =>
    rw [avg_sub,avg_event,avg_const]
    have hwd : Realizes idx w.d := by rwa [eq]
    exact sub_nonpos.mpr (actual_tails lc a o (t:=t) (w:=w) (u:=u) mem hwd lbl)

end Scores
end
end Aigner.Runs
