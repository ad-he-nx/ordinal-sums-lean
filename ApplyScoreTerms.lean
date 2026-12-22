module

public import ApplyTriggers
public import ApplyCap

@[expose] public section

/-! The sign of the additional score terms follows solely from the
admissibility checks in the verified tree, the early estimates and
the assumption of a positive run mean. -/
namespace Aigner.Runs
open Prefix
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

def Term (idx : P → ℕ) (n : ℕ) (p : P) (K : ℚ) : Prop :=
  ∀ i v : P, 7 ≤ idx i → idx i ≤ idx v → idx v = n →
    meanRank i ≤ 7/10*idx i + K + 12*(I idx n p + prob P v p)

structure Extras (idx : P → ℕ) (y z : P) (n q : ℕ) : Prop where
  two : q = 2 → 65/3000 ≤ I idx n y
  four : q = 4 → 130/3000 ≤ I idx n z
  three : q = 3 → Term idx n y (341/100)
  five : q = 5 → Term idx n z (362/100)

lemma Early.extraTerms (a : Early x y z idx) (o : Opening x y z)
    (b : AtMost P (1/3)) (pos : 0 < t x y z) {d : Masks} {q : ℕ}
    (hd : Realizes idx d) (lo : 4 ≤ d.length) (hi : d.length ≤ 10)
    (adm : admissible d q = true) : Extras idx y z d.length q := by
  have e := a.eq_start o
  have bounds := a.missing_bounds o b pos (n:=d.length) (by omega)
  constructor
  · rintro rfl
    have no : 5 ∉ d := by simpa [admissible] using adm
    exact bounds.1 (a.not_named o (.inr ⟨rfl,rfl⟩) hd no)
  · rintro rfl
    have no : 3 ∉ d := by simpa [admissible] using adm
    exact bounds.2 (a.not_named o (.inl ⟨rfl,rfl⟩) hd no)
  · rintro rfl
    have tri : 3 ∉ d ∨ (d.count 3 = 1 ∧ d.idxOf (8-3) < d.idxOf 3) := by
      simpa [admissible] using adm
    obtain ⟨u,hu,pr⟩ := a.must_follow o pos (c:=z) (p:=y)
      (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) hd tri
    have pair := (mask_of o e (.inl hu)).resolve_right
      (fun h => hu.2 ((h z).mpr (.inr rfl)))
    intro i v k le eq
    rw [← eq]
    exact a.delayed o i v k le (eq.trans_le hi) (eq.trans_lt pr) pair (.inl ⟨rfl,rfl⟩)
  · rintro rfl
    have tri : 5 ∉ d ∨ (d.count 5 = 1 ∧ d.idxOf (8-5) < d.idxOf 5) := by
      simpa [admissible] using adm
    obtain ⟨u,hu,pr⟩ := a.must_follow o pos (c:=y) (p:=z)
      (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) hd tri
    have pair := (mask_of o e (.inr hu)).resolve_left
      (fun h => hu.2 ((h y).mpr (.inr rfl)))
    intro i v k le eq
    rw [← eq]
    exact a.delayed o i v k le (eq.trans_le hi) (eq.trans_lt pr) pair (.inr ⟨rfl,rfl⟩)

theorem Early.reaches_score (a : Early x y z idx) (o : Opening x y z)
    (b : AtMost P (1/3)) (pos : 0 < t x y z) (pad : ∃ v, 10 ≤ idx v) :
    ∃ d l, Scored [0,0,1] tree d l ∧ checkLabel d l = true ∧ Realizes idx d ∧
      Extras idx y z d.length l.q := by
  obtain ⟨d,l,sc,ok,hd⟩ := a.scored o b pos pad
  refine ⟨d,l,sc,ok,hd,?_⟩
  simp only [checkLabel,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact a.extraTerms o b pos hd ok.1.1.1 ok.1.1.2.1 ok.2

end Aigner.Runs
