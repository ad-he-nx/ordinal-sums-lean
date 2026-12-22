module

public import ApplyMasks

@[expose] public section

/-! The 144 survival branches cannot occur when the run mean is
positive. Hence, after padding, the actual poset reaches one of the
2,873 score rows. This step does not use a score inequality. -/
namespace Aigner.Runs
open Prefix
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

lemma Early.initial (a : Early x y z idx) (o : Opening x y z) :
    Realizes idx [0,0,1] := by
  intro i m h
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  change i < 3 at hi
  have t : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases t with rfl|rfl|rfl <;> simp at h <;> subst m
  · exact ⟨x,a.start.1,fun j => by simp [o.min₁]⟩
  · exact ⟨y,a.start.2.1,fun j => by simp [o.min₂]⟩
  · refine ⟨z,a.start.2.2,?_⟩
    intro j
    rw [show (1:ℕ) = 2^0 from rfl,Nat.testBit_two_pow,decide_eq_true_iff]
    constructor
    · rintro rfl
      exact ⟨x,a.start.1,o.xz⟩
    · rintro ⟨v,q,g⟩
      rw [zpred o (a.eq_start o) _ g,a.start.1] at q
      omega

lemma Early.more (a : Early x y z idx) (o : Opening x y z)
    (pad : ∃ v, 10 ≤ idx v) {d : Masks} (h : Realizes idx d)
    (lo : 3 ≤ d.length) (hi : d.length < 10) :
    ∃ m, legal d m ∧ Realizes idx (d++[m]) := by
  obtain ⟨p,hp⟩ := pad
  obtain ⟨u,hu⟩ := a.reach_label (k:=d.length+1) p (by omega) (by omega)
  obtain ⟨m,s,cap⟩ := a.mask u.val
  rw [hu,Nat.add_sub_cancel] at cap
  obtain ⟨nx,ny,nz⟩ := u.property
  obtain ⟨l,r⟩ := o.successors (a.eq_start o) u.val nx ny
  have one : m.testBit 0 = true := (s 0).mpr ⟨x,a.start.1,l⟩
  have two : m.testBit 1 = true ∨ m.testBit 2 = true :=
    (r nz).imp (fun w => (s 1).mpr ⟨y,a.start.2.1,w⟩)
      (fun w => (s 2).mpr ⟨z,a.start.2.2,w⟩)
  refine ⟨m,⟨?_,cap,a.closed s d 0 (by simpa [Realizes] using h)⟩,h.next hu s⟩
  by_contra! less
  have t : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases t with rfl|rfl|rfl <;> revert one two <;> decide

lemma Early.read_mask (a : Early x y z idx) {d : Masks} (h : Realizes idx d)
    {u : P} (le : idx u ≤ d.length) {m : ℕ} (s : Shows idx u m) : m ∈ d := by
  have hi := a.pos u
  have lt : idx u - 1 < d.length := by omega
  obtain ⟨v,q,t⟩ := h _ _ (List.getElem?_eq_getElem lt)
  have he : v = u := a.inj (by omega)
  subst v
  have eq : d[idx u-1] = m := Nat.eq_of_testBit_eq fun j =>
    Bool.eq_iff_iff.mpr ((t j).trans (s j).symm)
  exact eq ▸ List.getElem_mem lt

omit [Fintype P] in
lemma pair_mask {p u : P} (d : ∀ i, i < u ↔ i = x ∨ i = p)
    (hx : idx x = 1) {k : ℕ} (hp : idx p = k+1) :
    Shows idx u (2^0 ||| 2^k) := by
  intro j
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,Nat.testBit_two_pow,
    decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨x,hx,(d x).mpr (.inl rfl)⟩
    · exact ⟨p,hp,(d p).mpr (.inr rfl)⟩
  · rintro ⟨v,q,h⟩
    rcases (d v).mp h with rfl|rfl <;> omega

theorem Early.scored (a : Early x y z idx) (o : Opening x y z)
    (b : AtMost P (1/3)) (pos : 0 < t x y z) (pad : ∃ v, 10 ≤ idx v) :
    ∃ d l, Scored [0,0,1] tree d l ∧ checkLabel d l = true ∧ Realizes idx d := by
  let goal := ∃ d l, Scored [0,0,1] tree d l ∧ checkLabel d l = true ∧ Realizes idx d
  change goal
  refine by_prefix (fun d => 3 ≤ d.length → Realizes idx d → goal) ?_ ?_ ?_
    (by decide) (a.initial o)
  · intro d survive _ hd
    simp [Prefix.survival] at survive
    obtain ⟨⟨len,three⟩,five⟩ := survive
    obtain ⟨u,sp,le⟩ := a.by_eight o b pos
    have hu : idx u.val ≤ d.length := len.symm ▸ le
    exfalso
    rcases mask_of o (a.eq_start o) sp with h|h
    · exact three (a.read_mask hd hu (pair_mask h a.start.1 (k:=1) a.start.2.1))
    · exact five (a.read_mask hd hu (pair_mask h a.start.1 (k:=2) a.start.2.2))
  · exact fun d l sc ok _ hd => ⟨d,l,sc,ok,hd⟩
  · intro d hi ih lo hd
    obtain ⟨m,hm,s⟩ := a.more o pad hd lo hi
    exact ih m hm (by simp; omega) s

end Aigner.Runs
