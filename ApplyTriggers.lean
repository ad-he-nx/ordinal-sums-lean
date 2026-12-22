module

public import ApplyPath
public import ApplyGap

@[expose] public section

/-! When a score claims the existence of a later point of mask 3
or 5, justify it using the actual mask list and singleton comparison. -/
namespace Aigner.Runs
open Prefix
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

lemma idx_unique {d : Masks} {q i : ℕ} (one : d.count q = 1) (h : d[i]? = some q) :
    i = d.idxOf q := by
  induction d generalizing i with
  | nil => simp at h
  | cons m d ih =>
    rw [List.count_cons] at one
    rw [List.idxOf_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      simp [h]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      have l := List.count_pos_iff.mpr (List.mem_iff_getElem?.mpr ⟨i,h⟩)
      split
      next a => rw [ite_eq_left a] at one; omega
      next a => rw [ite_eq_right a,add_zero] at one; rw [ih one h]

def Kind (y z c : P) (q : ℕ) := (c=z ∧ q=3) ∨ (c=y ∧ q=5)

lemma Early.mask_kind (a : Early x y z idx) (o : Opening x y z) {q : ℕ} {c : P}
    (k : Kind y z c q) (u : Rem x y z) :
    candidate (rest x y z) c u ↔ Shows idx u.val q := by
  have e := a.eq_start o
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · constructor
    · intro h
      have d := (mask_of o e (.inl h)).resolve_right
        (fun g => h.2 ((g c).mpr (.inr rfl)))
      exact pair_mask d a.start.1 (k:=1) a.start.2.1
    intro h
    constructor
    · intro v lt
      have q := (a.has_bit (v:=v.val) h).mpr lt
      have hi := a.rem_idx v
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt
        (show 3 < 2^(idx v.val-1) from lt_of_lt_of_le (by decide : 3 < 2^3)
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm.trans q)
    · intro lt
      have q := (a.has_bit (v:=c) h).mpr lt
      rw [a.start.2.2] at q
      contradiction
  · constructor
    · intro h
      have d := (mask_of o e (.inr h)).resolve_left
        (fun g => h.2 ((g c).mpr (.inr rfl)))
      exact pair_mask d a.start.1 (k:=2) a.start.2.2
    intro h
    constructor
    · intro v lt
      have q := (a.has_bit (v:=v.val) h).mpr lt
      have hi := a.rem_idx v
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt
        (show 5 < 2^(idx v.val-1) from lt_of_lt_of_le (by decide : 5 < 2^3)
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm.trans q)
    · intro lt
      have q := (a.has_bit (v:=c) h).mpr lt
      rw [a.start.2.1] at q
      contradiction

lemma Early.of_occurrence (a : Early x y z idx) (o : Opening x y z) {q i : ℕ} {c : P}
    (k : Kind y z c q) {d : Masks} (hd : Realizes idx d) (m : d[i]? = some q) :
    ∃ u : Rem x y z, candidate (rest x y z) c u ∧ idx u.val = i+1 := by
  obtain ⟨u,e,s⟩ := hd _ _ m
  have other : rest x y z u := by
    have z1 : q.testBit 0 = true := k.elim (fun h => by rw [h.2]; decide)
      (fun h => by rw [h.2]; decide)
    have l : x < u := by
      obtain ⟨v,h,lt⟩ := (s 0).mp z1
      rwa [a.inj (h.trans a.start.1.symm)] at lt
    refine ⟨l.ne.symm,fun eq => o.min₂ x (eq ▸ l),?_⟩
    rintro rfl
    have bit {j : ℕ} (jpos : 0 < j) : q.testBit j ≠ true := by
      intro yes
      obtain ⟨v,h,lt⟩ := (s j).mp yes
      rw [zpred o (a.eq_start o) v lt,a.start.1] at h
      omega
    rcases k with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact bit (j:=1) (by decide) (by decide)
    · exact bit (j:=2) (by decide) (by decide)
  exact ⟨⟨u,other⟩,(a.mask_kind o k _).mpr s,e⟩

lemma Early.not_named (a : Early x y z idx) (o : Opening x y z) {q : ℕ} {c : P}
    (k : Kind y z c q) {d : Masks} (hd : Realizes idx d) (m : q ∉ d) :
    ∀ u : Rem x y z, candidate (rest x y z) c u → d.length < idx u.val := by
  intro u h
  exact lt_of_not_ge (fun le => m (a.read_mask hd le ((a.mask_kind o k u).mp h)))

lemma Early.must_follow (a : Early x y z idx) (o : Opening x y z) (pos : 0 < t x y z)
    {q : ℕ} {c p : P} (k : Kind y z c q) (other : Kind y z p (8-q))
    {d : Masks} (hd : Realizes idx d)
    (trigger : q ∉ d ∨ (d.count q = 1 ∧ d.idxOf (8-q) < d.idxOf q)) :
    ∃ u : Rem x y z, candidate (rest x y z) c u ∧ d.length < idx u.val := by
  have e := a.eq_start o
  rcases trigger with no|⟨one,lt⟩
  · have gt : 0 < total (rest x y z) c := by
      have pp : (0:ℚ) < (extensions (Rem x y z)).card := by exact_mod_cast extensions_pos _
      have l := mul_pos pos pp
      rw [kind_total o e (show c=z ∨ c=y from k.imp And.left And.left)] at l
      exact_mod_cast l
    obtain ⟨u,h⟩ := candidate_exists gt
    exact ⟨u,h,a.not_named o k hd no _ h⟩
  have mq := List.idxOf_lt_length_iff.mpr (List.count_pos_iff.mp
    (by omega : 0 < d.count q))
  have mp := lt.trans mq
  obtain ⟨u,hu,iu⟩ := a.of_occurrence o k hd
    ((List.getElem?_eq_getElem mq).trans (congrArg some (List.getElem_idxOf mq)))
  obtain ⟨v,hv,iv⟩ := a.of_occurrence o other hd
    ((List.getElem?_eq_getElem mp).trans (congrArg some (List.getElem_idxOf mp)))
  have diff : idx v.val < idx u.val := by omega
  have ne : u ≠ v := fun eq => diff.ne (by rw [eq])
  have tags : (c=z ∧ p=y) ∨ (c=y ∧ p=z) := by
    rcases k with ⟨l,k⟩|⟨l,k⟩ <;> rcases other with ⟨r,g⟩|⟨r,g⟩ <;> first | omega | tauto
  by_contra! no
  have only (w : Rem x y z) (hw : candidate (rest x y z) c w) : w = u := by
    have le := no w hw
    have t : idx w.val - 1 < d.length := by have := a.pos w.val; omega
    obtain ⟨j,l,s⟩ := hd _ _ (List.getElem?_eq_getElem t)
    have eq : j = w.val := a.inj (by have := a.pos w.val; omega)
    subst j
    have same := (a.mask_kind o k w).mp hw
    have qm : d[idx w.val-1] = q := Nat.eq_of_testBit_eq fun b =>
      Bool.eq_iff_iff.mpr ((s b).trans (same b).symm)
    have t' := idx_unique one ((List.getElem?_eq_getElem t).trans (congrArg some qm))
    exact Subtype.ext (a.inj (by have := a.pos w.val; omega))
  have l := alone hu (fun ⟨w,hw,n⟩ => n (only w hw))
  exact (singleton_full o e tags ne hu.1 hv.1 l hv.2).not_ge (a.inv _ _ diff)

end Aigner.Runs
