module

public import ApplyLast

@[expose] public section

/-! A short certificate for a backward rank cap. A link 3j+r points
to label j+1. Rule numbers 0,1,2 select the span, order, and insertion
bounds. A missing mask or illegal step rejects the certificate. -/
namespace Aigner.Runs
open Finset Prefix
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

def initialCap (i : ℕ) := if i < 3 then 1000*i+1334 else 1000*(i+1)+1688

def derive (d : Masks) (i : ℕ) : List ℕ → Option ℕ
  | [] => some (initialCap i)
  | r :: rs => do
    let j := r/3
    let mask ← d[j]?
    let v ← derive d j rs
    if r%3 = 0 then
      if j = i+1 then some (v-666) else none
    else if mask.testBit i then
      if r%3 = 1 then some (v-1000)
      else
        let child ← d[i]?
        let k ← Mcap child
        some ((v+k+1)/2)
    else none

lemma mean_order (h : x < y) : meanRank x + 1 ≤ meanRank y := by
  have n : mass x+(extensions P).card ≤ mass y := by
    have e (f) (hf : f ∈ extensions P) : rank x f + 1 ≤ rank y f := by
      have lt := Fin.lt_def.mp (mem_extensions.mp hf h)
      unfold rank
      omega
    simpa [sum_add_distrib,mass] using sum_le_sum e
  have q : (mass x:ℚ)+(extensions P).card ≤ mass y := by exact_mod_cast n
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (extensions P).card by exact_mod_cast extensions_pos P)
  rw [add_mul,one_mul,mean_eq,mean_eq]
  exact q

lemma Early.raw_bound (a : Early x y z idx) (o : Opening x y z)
    {u : P} {i : ℕ} (ui : idx u = i+1) : 1000*meanRank u ≤ initialCap i := by
  have e := a.eq_start o
  have t := t_le_one o e
  obtain ⟨l,m,r⟩ := rank_bounds o e
  by_cases lt : i < 3
  · have s : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases s with rfl|rfl|rfl
    · rw [a.inj (ui.trans a.start.1.symm),l]
      norm_num [initialCap]
    · rw [a.inj (ui.trans a.start.2.1.symm)]
      norm_num [initialCap]; linarith
    · rw [a.inj (ui.trans a.start.2.2.symm)]
      norm_num [initialCap]; linarith
  have h := (a.disp u).2
  rw [ui] at h
  unfold Rank.D at h
  rw [initialCap,ite_eq_right lt]
  push_cast at h ⊢
  linarith

lemma Early.derive_cap (a : Early x y z idx) (o : Opening x y z)
    {d : Masks} (hd : Realizes idx d) {u : P} {i b : ℕ} {rs : List ℕ}
    (ui : idx u = i+1) (check : derive d i rs = some b) :
    1000*meanRank u ≤ b := by
  induction rs generalizing u i b with
  | nil =>
    simp only [derive,Option.some.injEq] at check
    subst b
    exact a.raw_bound o ui
  | cons r rs ih =>
    let j := r/3
    obtain ⟨m,hm⟩ : ∃ m, d[j]? = some m := by
      cases h : d[j]? with
      | none => simp [derive,show r/3 = j by rfl,h] at check
      | some m => exact ⟨m,rfl⟩
    obtain ⟨w,wi,sw⟩ := hd _ _ hm
    cases hv : derive d j rs with
    | none => simp [derive,show r/3 = j by rfl,hm,hv] at check
    | some v =>
      have cap := ih wi hv
      simp only [derive,show r/3 = j by rfl,hm,hv] at check
      by_cases zero : r%3 = 0
      · by_cases eq : j=i+1
        · simp [zero,eq] at check
          have low : (v:ℚ) ≤ b+666 := by exact_mod_cast (show v ≤ b+666 by omega)
          have span := a.span u w (by omega)
          rw [show idx w-idx u = 1 by omega] at span
          have l : (666:ℚ)/1000 ≤ Rank.L ((1:ℕ):ℚ) := by decide +kernel
          have h : meanRank u + (666:ℚ)/1000 ≤ meanRank w := (add_le_add le_rfl l).trans span
          linarith only [cap,low,h]
        · simp [zero,eq] at check
      have bit : m.testBit i = true := by
        by_contra no
        simp [zero,no] at check
      have lt : u < w := (a.has_bit sw).mp (by rwa [ui,Nat.add_sub_cancel])
      by_cases order : r%3 = 1
      · simp [bit,order] at check
        have lo : (v:ℚ) ≤ b+1000 := by exact_mod_cast (show v ≤ b+1000 by omega)
        linarith only [lo,cap,mean_order lt]
      cases hi : d[i]? with
      | none => simp [zero,order,hi] at check
      | some child =>
        cases table : Mcap child with
        | none => simp [zero,order,hi,table] at check
        | some k =>
          simp [zero,bit,order,hi,table] at check
          obtain ⟨u',eq,s⟩ := hd _ _ hi
          obtain rfl := a.inj (eq.trans ui.symm)
          have up := a.bound_M o s table
          have le : (v:ℚ)+k ≤ 2*b := by exact_mod_cast (show v+k ≤ 2*b by omega)
          linarith only [up,insertion_cap lt,cap,le]

end Aigner.Runs
