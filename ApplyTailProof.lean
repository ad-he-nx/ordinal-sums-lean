module

public import ApplyDeriv
public import ApplyAignerChecks

@[expose] public section

/-! Identify the number of predecessors with the mask count and
link the rank cap to the shifted tail threshold actually used by
the score program. -/
namespace Aigner.Runs
open Tails Finset Prefix
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

def population (m n : ℕ) := ((List.range n).filter m.testBit).length

lemma Early.population_eq (a : Early x y z idx) {u : P} {m i : ℕ} (ui : idx u = i+1)
    (s : Shows idx u m) : population m i = base u := by
  unfold population
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  unfold Tails.base
  symm
  apply Finset.card_bij (fun v _ => idx v-1)
  · intro v mv
    have lt := (mem_filter.mp mv).2
    have h := a.order _ _ lt
    have pos := a.pos v
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),(a.has_bit s).mpr lt⟩)
  · intro v _ w _ eq
    exact a.inj (by have := a.pos v; have := a.pos w; omega)
  · intro j mj
    obtain ⟨_,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp mj)
    obtain ⟨v,q,lt⟩ := (s j).mp h
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,lt⟩,by omega⟩

structure Witness where
  d : Masks
  horizon : ℕ
  links : List ℕ

def Witness.check (w : Witness) (a : Test) : Bool :=
  let i := a.label-1
  match w.d[i]?, derive w.d i w.links with
  | some m, some cap =>
    let b := population m i
    decide (0 < a.label ∧ cap = a.h+1000*b ∧ w.horizon+1+a.column = b+a.s)
  | _, _ => false

theorem Witness.sound (w : Witness) (lc : RankLC P) (a : Early x y z idx) (o : Opening x y z)
    {t : Test} (member : t ∈ tests) (pass : w.check t)
    (hd : Realizes idx w.d) {u : P} (label : idx u = t.label) :
    (((extensions P).filter (fun f => rank u f > w.horizon + 1 + t.column)).card:ℚ) /
      (extensions P).card ≤ (t.p:ℚ)/1000000 := by
  let i := t.label-1
  have ui : idx u = i+1 := by have := a.pos u; unfold i; omega
  unfold check at pass
  dsimp only at pass
  split at pass
  next m cap hm hc =>
    obtain ⟨v,q,s⟩ := hd _ _ hm
    obtain rfl := a.inj (q.trans ui.symm)
    have h := a.derive_cap o hd ui hc
    obtain ⟨_,c,b⟩ := of_decide_eq_true pass
    rw [a.population_eq ui s] at c b
    rw [b]
    apply tail_caps lc member
    rw [c] at h
    push_cast at h
    linarith
  next => contradiction

end Aigner.Runs
