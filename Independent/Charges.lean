module

public import Independent.Interleave

@[expose] public section

/-!
The score of one extension. The rank and inversion terms are charged
when the corresponding named point is placed. The first exterior point
determines whether any marked point is late.
-/
namespace Aigner.Runs.Shuffle.Layout
open Observations Finset Tails
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {n : ℕ} {idx : P → ℕ}
    {s : Row n} {w : List P} {i : Fin n} {v : P} {f : Ranks P}

def Initial (f : Ranks P) (w : List P) :=
  w.Nodup ∧ (w.Pairwise fun u v => f v < f u) ∧
  ∀ u ∈ w, ∀ v, f v ≤ f u → v ∈ w

omit [PartialOrder P] in
lemma initial_full (f : Ranks P) : Initial f (reversed f) := by
  refine ⟨List.nodup_reverse.mpr (List.nodup_ofFn.mpr f.symm.injective),?_,
    fun _ _ u _ => rev_mem f u⟩
  rw [reversed,List.pairwise_reverse,List.pairwise_ofFn]
  intro i j h
  simpa only [f.apply_symm_apply] using h

omit [PartialOrder P] in
lemma Initial.before (h : Initial f (v::w)) (u : P) : u ∈ w ↔ f u < f v := by
  constructor
  · exact (List.pairwise_cons.mp h.2.1).1 u
  · intro l
    exact (List.mem_cons.mp (h.2.2 _ List.mem_cons_self _ l.le)).resolve_left
      (fun e => l.ne (congrArg f e))

omit [PartialOrder P] in
lemma Initial.through (h : Initial f (v::w)) (u : P) : u ∈ v::w ↔ f u ≤ f v := by
  rw [List.mem_cons,h.before,le_iff_eq_or_lt,f.injective.eq_iff]

omit [PartialOrder P] in
lemma Initial.tail (h : Initial f (v::w)) : Initial f w := by
  refine ⟨(List.nodup_cons.mp h.1).2,(List.pairwise_cons.mp h.2.1).2,?_⟩
  exact fun _ a u b => (h.before u).mpr (lt_of_le_of_lt b ((h.before _).mp a))

omit [PartialOrder P] in
lemma Initial.rank_eq (h : Initial f (v::w)) : rank v f = w.length + 1 := by
  have eq : Tails.prior f v = w.toFinset := by
    ext u
    simp [Tails.prior,h.before]
  rw [rank,← card_prior,eq,List.toFinset_card_of_nodup h.tail.1]

variable (L : Layout idx s)

omit [Fintype P] in
lemma length_eq (h : w.Nodup) : (outside idx n w).length + (L.seen w).card = w.length := by
  induction w with
  | nil => simp [outside,seen]
  | cons v w ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
    specialize ih nd
    rcases le_or_gt (idx v) n with le|gt
    · obtain ⟨i,rfl⟩ := L.name le
      rw [L.out_named,L.seen_named,card_insert_of_notMem (mt L.mem_seen.mp nm)]
      simp only [List.length_cons]
      omega
    · rw [out_outer _ gt,L.seen_outer _ gt]
      simp only [List.length_cons,List.length_append,List.length_nil]
      omega

def dropped (f : Ranks P) :=
  ∃ i ∈ s.q, ∃ u, n < idx u ∧ f u < f (L.pt i)

def placeCharge (f : Ranks P) (i : Fin n) : ℤ :=
  (rank (L.pt i) f : ℤ) * s.rank i +
  (∑ j : Fin n, if s.horizon+1+j.val < rank (L.pt i) f then (s.tail i j : ℤ) else 0) +
  ∑ j : Fin n, if i < j ∧ f (L.pt j) < f (L.pt i) then s.inv i j else 0

def firstCharge (f : Ranks P) (w : List P) : ℤ :=
  if outside idx n w ≠ [] ∧ L.dropped f then s.mark else 0

lemma charge_eq (h : Initial f (L.pt i::w)) :
    s.charge (outside idx n w).length (L.seen (L.pt i::w)) i = L.placeCharge f i := by
  have len := L.length_eq h.1
  rw [L.out_named,List.length_cons,← h.rank_eq] at len
  unfold Row.charge placeCharge
  dsimp only
  rw [len]
  congr 1
  rw [seen,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [h.through]
  by_cases lt : i < j
  · have ne := f.injective.ne (L.pt_inj.ne lt.ne.symm)
    have q : f (L.pt j) < f (L.pt i) ↔ f (L.pt j) ≤ f (L.pt i) :=
      ⟨le_of_lt,fun h => lt_of_le_of_ne h ne⟩
    simp [q,lt]
  · simp [lt]

lemma fee_eq (gt : n < idx v) (h : Initial f (v::w)) :
    L.firstCharge f (v::w) =
      L.firstCharge f w + s.fee (outside idx n w).length (L.seen w) := by
  unfold firstCharge Row.fee
  rw [out_outer _ gt]
  by_cases empty : outside idx n w = []
  · have eq : L.dropped f ↔ ¬ s.q ⊆ L.seen w := by
      constructor
      · rintro ⟨i,hi,u,hu,l⟩ sub
        have uv := l.trans ((h.before _).mp (L.mem_seen.mp (sub hi)))
        have m : u ∈ outside idx n w := mem_outside.mpr ⟨(h.before u).mpr uv,hu⟩
        simp [empty] at m
      · intro no
        obtain ⟨i,hi,miss⟩ := not_subset.mp no
        have ne : v ≠ L.pt i := fun e => gt.not_ge (e.symm ▸ L.small i)
        exact ⟨i,hi,v,gt,lt_of_le_of_ne (le_of_not_gt
          (fun l => miss (L.mem_seen.mpr ((h.before _).mpr l)))) (f.injective.ne ne)⟩
    simp [eq,empty]
  · simp [empty]

lemma running (h : Initial f w) :
    L.cost w = s.z + (∑ i ∈ L.seen w, L.placeCharge f i) + L.firstCharge f w := by
  induction w with
  | nil => simp [cost,seen,firstCharge,outside]
  | cons v w ih =>
    specialize ih h.tail
    rcases le_or_gt (idx v) n with le|gt
    · obtain ⟨i,rfl⟩ := L.name le
      have fresh : i ∉ L.seen w := mt L.mem_seen.mp (List.nodup_cons.mp h.1).1
      rw [L.cost_named rfl rfl,L.charge_eq h,ih,L.seen_named,sum_insert fresh]
      simp only [firstCharge,L.out_named]
      ring
    · rw [L.cost_outer gt rfl rfl,ih,L.seen_outer _ gt,L.fee_eq gt h,add_assoc]

theorem formula (f : Ranks P) :
    L.cost (reversed f) = s.z + (∑ i, L.placeCharge f i) +
      if L.dropped f then s.mark else 0 := by
  have seen : L.seen (reversed f) = univ := by ext i; simp [L.mem_seen,rev_mem]
  rw [L.running (initial_full f),seen,firstCharge]
  by_cases h : L.dropped f
  · obtain ⟨i,_,u,hu,_⟩ := id h
    have ne : outside idx n (reversed f) ≠ [] := List.ne_nil_of_mem
      (mem_outside.mpr ⟨rev_mem f u,hu⟩)
    simp [ne,h]
  · simp [h]

end
end Aigner.Runs.Shuffle.Layout
