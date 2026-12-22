module

public import ApplyScoreTerms

@[expose] public section

/-! The five explicit bounds on predecessor ranks used for caps.
For mask 7, the smaller of the two remaining ranks equals 1 on start
21 and 2 on each of starts 12 and 13. -/
namespace Aigner.Runs
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

lemma max7 (o : Opening x y z) (e : EqualStarts x y z) {u : P}
    (d : ∀ i, i < u ↔ i = x ∨ i = y ∨ i = z) :
    M u = meanRank y + meanRank z - 5/3 := by
  have E : univ.filter (fun v => v < u) = {x,y,z} := by ext v; simp [d]
  have q (f) (hf : f ∈ extensions P) :
      predLast u f + 2 = rank y f + rank z f + if f y < f x then (1:ℕ) else 0 := by
    have lx := Fin.lt_def.mp (mem_extensions.mp hf o.xz)
    simp only [predLast,E,sup_insert,sup_singleton,rank]
    split
    next h =>
      have m := mem_starts.mp (show f ∈ starts y x by
        rw [eq21 o e]
        exact mem_filter.mpr ⟨hf,h⟩)
      obtain ⟨_,l,r⟩ := m
      omega
    next h =>
      have xy := lt_of_le_of_ne (le_of_not_gt h) (f.injective.ne o.xy)
      rcases lt_or_gt_of_ne (f.injective.ne o.yz) with yz|zy
      · have m := mem_starts.mp (show f ∈ starts x y by
          rw [eq12 o]
          exact mem_middle.mpr ⟨mem_extensions.mp hf,xy,yz⟩)
        have y1 := m.2.2
        have l := Fin.lt_def.mp yz
        omega
      · have m := mem_starts.mp (show f ∈ starts x z by
          rw [eq13 o]
          exact mem_filter.mpr ⟨hf,zy⟩)
        have z1 := m.2.2
        have l := Fin.lt_def.mp zy
        omega
  have h := sum_congr (s₁:=extensions P) rfl q
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,sum_boole] at h
  have p : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  have g : ((before y x).card:ℚ) = (1/3)* (extensions P).card := by
    apply (div_eq_iff p.ne').mp
    exact e.two
  have q' : (↑(∑ f ∈ extensions P, predLast u f):ℚ)+(extensions P).card*2 =
      (mass y:ℚ)+mass z+(before y x).card := by exact_mod_cast h
  apply mul_right_cancel₀ p.ne'
  rw [M,div_mul_cancel₀ _ p.ne',sub_mul,add_mul,mean_eq,mean_eq]
  linarith only [q',g]

def Mcap : ℕ → Option ℕ
  | 0 => some 0
  | 1 => some 1334
  | 3 => some 2667
  | 5 => some 3334
  | 7 => some 4000
  | _ => none

lemma Early.bits0 (a : Early x y z idx) {u : P} (d : Shows idx u 0) : M u = 0 := by
  have h : univ.filter (fun i => i < u) = ∅ := by
    ext i
    simp [← a.has_bit (v:=i) d]
  simp [M,predLast,h]

lemma Early.bits (a : Early x y z idx) (i : P) :
    (idx i - 1 = 0 ↔ i=x) ∧ (idx i - 1 = 1 ↔ i=y) ∧ (idx i - 1 = 2 ↔ i=z) := by
  have t := a.pos i
  obtain ⟨l,m,n⟩ := a.start
  rw [← a.inj.eq_iff (a:=i) (b:=x),← a.inj.eq_iff (a:=i) (b:=y),
    ← a.inj.eq_iff (a:=i) (b:=z)]
  omega

lemma Early.bound_M (a : Early x y z idx) (o : Opening x y z)
    {u : P} {m k : ℕ} (d : Shows idx u m) (table : Mcap m = some k) :
    1000*M u ≤ (k:ℚ) := by
  have e := a.eq_start o
  have ty := t_le_one o e
  obtain ⟨hx,hy,hz⟩ := rank_bounds o e
  have aux (i : P) : (i < u) ↔ m.testBit (idx i-1) = true := (a.has_bit d).symm
  unfold Mcap at table
  split at table <;> try contradiction
  · obtain rfl := Option.some.inj table
    rw [a.bits0 d]; norm_num
  · obtain rfl := Option.some.inj table
    have g (i : P) : i < u ↔ i=x := by
      rw [aux,show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_iff,eq_comm]
      exact (a.bits i).1
    have h : univ.filter (fun i => i < u) = {x} := by ext i; simp [g]
    have eq : M u = meanRank x := by simp only [M,meanRank,mass,predLast,h,sup_singleton]
    rw [eq,hx]; norm_num
  · obtain rfl := Option.some.inj table
    have g (i : P) : i < u ↔ i=x ∨ i=y := by
      rw [aux,show (3:ℕ) = 2^0 ||| 2^1 by rfl,Nat.testBit_or,Bool.or_eq_true,
        Nat.testBit_two_pow,Nat.testBit_two_pow,decide_eq_true_iff,decide_eq_true_iff,
        eq_comm (a:=0),eq_comm (a:=1),(a.bits i).1,(a.bits i).2.1]
    rw [mean_last_y o e g]; norm_num; linarith
  · obtain rfl := Option.some.inj table
    have g (i : P) : i < u ↔ i=x ∨ i=z := by
      rw [aux,show (5:ℕ) = 2^0 ||| 2^2 by rfl,Nat.testBit_or,Bool.or_eq_true,
        Nat.testBit_two_pow,Nat.testBit_two_pow,decide_eq_true_iff,decide_eq_true_iff,
        eq_comm (a:=0),eq_comm (a:=2),(a.bits i).1,(a.bits i).2.2]
    rw [mean_last_z o g]; norm_num; linarith
  · obtain rfl := Option.some.inj table
    have g (i : P) : i < u ↔ i=x ∨ i=y ∨ i=z := by
      rw [aux,show (7:ℕ) = 2^0 ||| (2^1 ||| 2^2) by rfl,Nat.testBit_or,Nat.testBit_or,
        Bool.or_eq_true,Bool.or_eq_true,Nat.testBit_two_pow,Nat.testBit_two_pow,
        Nat.testBit_two_pow,decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,
        eq_comm (a:=0),eq_comm (a:=1),eq_comm (a:=2),(a.bits i).1,(a.bits i).2.1,
        (a.bits i).2.2]
    rw [max7 o e g]; norm_num; linarith

end Aigner.Runs
