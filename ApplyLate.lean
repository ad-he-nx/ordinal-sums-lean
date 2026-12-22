module

public import ApplyRankDrop

@[expose] public section

/-! Delay probabilities. A delay beyond position
three is equivalent to choosing a nonzero slot. They also bound the
probability of any particular comparison with a point of R. -/
namespace Aigner.Runs
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {x y z : P}

noncomputable def delays (v : P) := (extensions P).filter (fun f => 2 < (f v).val)
noncomputable def lateProb (v : P) : ℚ := ((delays v).card:ℚ)/(extensions P).card

lemma Frame.late_sum (h : Frame R x y z) :
    (∑ f ∈ starts x y, if 2 < (f z).val then (1:ℕ) else 0) = Runs.total R z := by
  rw [h.total (fun f => if 2 < (f z).val then (1:ℕ) else 0)
    (fun _ j => if 0 < j.val then 1 else 0)
    (by intro f g j p; simp only [p.third,show 2 < j.val+2 ↔ 0 < j.val from by omega])]
  apply sum_congr rfl
  intro g _
  have lt0 : 0 < Fintype.card (Subtype R)+1 := by omega
  let j : Slot R := ⟨0,lt0⟩
  have hj : j ∈ slots z g := mem_slots.mpr (fun _ _ => Nat.zero_le _)
  rw [← add_sum_erase _ _ hj]
  have ez : (if 0 < j.val then (1:ℕ) else 0) = 0 := by simp [j]
  have ones (k) (m : k ∈ (slots z g).erase j) :
      (if 0 < k.val then (1:ℕ) else 0) = 1 := by
    have q : k.val ≠ 0 := fun q => (mem_erase.mp m).1 (Fin.ext q)
    exact ite_eq_left (Nat.pos_of_ne_zero q)
  rw [ez,zero_add,sum_congr rfl ones,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,
    card_erase_of_mem hj,card_slots]
  omega

lemma no_delay (a b : P) :
    (∑ f ∈ starts a b, if 2 < (f a).val then (1:ℕ) else 0) = 0 ∧
    (∑ f ∈ starts a b, if 2 < (f b).val then (1:ℕ) else 0) = 0 := by
  constructor <;> apply sum_eq_zero <;> intro f hf
  · rw [(mem_starts.mp hf).2.1]; decide
  · rw [(mem_starts.mp hf).2.2]; decide

lemma delay_counts (o : Opening x y z) (e : EqualStarts x y z) :
    (delays y).card = totalU x y z ∧ (delays z).card = 2*totalU x y z := by
  have a := split_sum o e (fun f => if 2 < (f y).val then (1:ℕ) else 0)
  rw [(no_delay y x).1,(no_delay x y).2,(frame13 o e).late_sum,sum_boole,zero_add,zero_add] at a
  have k := split_sum o e (fun f => if 2 < (f z).val then (1:ℕ) else 0)
  rw [(frame21 o e).late_sum,(frame12 o e).late_sum,(no_delay x z).2,sum_boole,add_zero] at k
  exact ⟨a.trans (equal_runs o e).symm,k.trans (two_mul _).symm⟩

theorem delay_prob (o : Opening x y z) (e : EqualStarts x y z) :
    lateProb y = Rank.runRatio (t x y z) / 3 ∧
    lateProb z = Rank.exceptional (t x y z) := by
  have hp : (0:ℚ) < (extensions (Rem x y z)).card := by exact_mod_cast extensions_pos _
  have h := t_pos x y z
  have q : (0:ℚ) < 1+t x y z := by linarith
  have l : (0:ℚ) < 3+3*t x y z := by linarith
  unfold lateProb Rank.runRatio Rank.exceptional
  rw [(delay_counts o e).1,(delay_counts o e).2,scale o e]
  push_cast
  rw [← t_mul]
  constructor <;> field_simp

lemma in_remainder (o : Opening x y z) (e : EqualStarts x y z)
    (u : Rem x y z) {f : Ranks P} (hf : f ∈ extensions P) : 2 ≤ (f u.val).val := by
  obtain ⟨a,b,c⟩ := u.property
  obtain ⟨l,r⟩ := o.successors e _ a b
  have xlt := Fin.lt_def.mp (mem_extensions.mp hf l)
  have aux (w : P) (ne : x ≠ w) (lt : w < u.val) : 2 ≤ (f u.val).val := by
    have wlt := Fin.lt_def.mp (mem_extensions.mp hf lt)
    have d : (f x).val ≠ (f w).val := fun h => ne (f.injective (Fin.ext h))
    omega
  exact (r c).elim (aux y o.xy) (aux z o.xz.ne)

lemma cmp_late (o : Opening x y z) (e : EqualStarts x y z) (u : Rem x y z) (p : P) :
    prob P u.val p ≤ lateProb p := by
  unfold prob lateProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro f h
  obtain ⟨hf,lt⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hf,lt_of_le_of_lt (in_remainder o e u hf) (Fin.lt_def.mp lt)⟩

end Aigner.Runs
