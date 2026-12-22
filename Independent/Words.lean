module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Counting the extensions of a finite strict order by their first letter. -/
namespace OrderWords
open Finset
open scoped Classical
noncomputable section

abbrev Points := Finset ℕ
abbrev Seq := List ℕ
abbrev Rel := ℕ → ℕ → Prop

structure Strict (r : Rel) : Prop where
  irrefl : ∀ i, ¬ r i i
  trans : ∀ {i j k}, r i j → r j k → r i k

def Free (r : Rel) (S : Points) (i : ℕ) := ∀ j ∈ S, ¬ r j i
def choices (r : Rel) (S : Points) := S.filter (Free r S)
def laws (r : Rel) (S : Points) : Finset Seq :=
  S.toList.permutations.toFinset.filter (fun w => w.Pairwise fun i j => ¬ r j i)
def mass (r : Rel) (S : Points) : ℚ := (laws r S).card

variable {r : Rel} {S T : Points} {x i j : ℕ} {w : Seq}

lemma Free.erase (f : Free r S i) (j : ℕ) : Free r (S.erase j) i :=
  fun k hk => f k (mem_erase.mp hk).2

lemma selected : i ∈ choices r S ↔ i ∈ S ∧ Free r S i := mem_filter

lemma form : w ∈ laws r S ↔ w.Nodup ∧ (∀ i, i ∈ w ↔ i ∈ S) ∧
    w.Pairwise (fun i j => ¬ r j i) := by
  rw [laws,mem_filter,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p.nodup_iff.mpr S.nodup_toList,fun _ => p.mem_iff.trans mem_toList,h⟩
  · rintro ⟨n,m,h⟩
    exact ⟨(List.perm_ext_iff_of_nodup n S.nodup_toList).mpr
      (fun i => (m i).trans mem_toList.symm),h⟩

lemma nd (h : w ∈ laws r S) : w.Nodup := (form.mp h).1
lemma inside (h : w ∈ laws r S) : x ∈ w ↔ x ∈ S := (form.mp h).2.1 _
lemma length (h : w ∈ laws r S) : w.length = S.card := by
  rw [laws,mem_filter,List.mem_toFinset,List.mem_permutations] at h
  exact h.1.length_eq.trans (length_toList _)

lemma ordered (s : Strict r) (hw : w ∈ laws r S) (hi : i ∈ w) (hj : j ∈ w)
    (lt : r i j) : w.idxOf i < w.idxOf j := by
  rcases lt_trichotomy (w.idxOf i) (w.idxOf j) with h|h|h
  · exact h
  · exact (s.irrefl j ((List.idxOf_inj hi).mp h ▸ lt)).elim
  · have t := List.pairwise_iff_getElem.mp (form.mp hw).2.2 _ _
      (List.idxOf_lt_length_iff.mpr hj) (List.idxOf_lt_length_iff.mpr hi) h
    rw [List.getElem_idxOf,List.getElem_idxOf] at t
    exact (t lt).elim

lemma start (s : Strict r) : i::w ∈ laws r S ↔
    i ∈ S ∧ Free r S i ∧ w ∈ laws r (S.erase i) := by
  rw [form,List.nodup_cons,List.pairwise_cons,form]
  constructor
  · rintro ⟨⟨n,d⟩,m,f,h⟩
    refine ⟨(m i).mp List.mem_cons_self,?_,d,?_,h⟩
    · intro j hj
      rcases List.mem_cons.mp ((m j).mpr hj) with rfl|a
      · exact s.irrefl _
      · exact f j a
    · intro j
      rw [mem_erase,← m j,List.mem_cons]
      by_cases e : j = i
      · subst j; simp [n]
      · simp [e]
  · rintro ⟨a,f,d,m,h⟩
    refine ⟨⟨fun b => notMem_erase i S ((m i).mp b),d⟩,?_,?_,h⟩
    · intro j
      rw [List.mem_cons,m,mem_erase]
      by_cases e : j = i
      · subst j; simp [a]
      · simp [e]
    · exact fun j b => f j (mem_erase.mp ((m j).mp b)).2

lemma nil_law (r : Rel) : laws r ∅ = {[]} := by
  ext w
  cases w with
  | nil => simp [form]
  | cons i w =>
    simp only [mem_singleton,List.cons_ne_nil,iff_false]
    exact fun h => notMem_empty i ((inside h).mp List.mem_cons_self)

lemma nonempty_word (ne : S.Nonempty) (hw : w ∈ laws r S) : w ≠ [] := by
  intro e
  have t := length hw
  rw [e,List.length_nil] at t
  exact (card_pos.mpr ne).ne t

lemma by_first (s : Strict r) (ne : S.Nonempty) (F : Seq → ℚ) :
    ∑ w ∈ laws r S, F w = ∑ i ∈ choices r S, ∑ w ∈ laws r (S.erase i), F (i::w) := by
  symm
  rw [← sum_sigma (σ:=fun _ => Seq) (choices r S) (fun i => laws r (S.erase i))
    (fun p => F (p.1::p.2))]
  refine sum_bij (fun p _ => p.1::p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨m,h⟩ := mem_sigma.mp hp
    exact (start s).mpr ⟨(selected.mp m).1,(selected.mp m).2,h⟩
  · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rfl
  · rintro (_|⟨i,u⟩) h
    · exact (nonempty_word ne h rfl).elim
    · obtain ⟨m,f,l⟩ := (start s).mp h
      exact ⟨⟨i,u⟩,mem_sigma.mpr ⟨selected.mpr ⟨m,f⟩,l⟩,rfl⟩

lemma exists_free (s : Strict r) (ne : S.Nonempty) : ∃ i ∈ S, Free r S i := by
  let pred (i : ℕ) := S.filter fun j => r j i
  obtain ⟨i,hi,b⟩ := exists_min_image S (fun i => (pred i).card) ne
  refine ⟨i,hi,fun j hj lt => (b j hj).not_gt (card_lt_card ?_)⟩
  constructor
  · intro k hk
    obtain ⟨m,l⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨m,s.trans l lt⟩
  · exact fun sub => s.irrefl j (mem_filter.mp (sub (mem_filter.mpr ⟨hj,lt⟩))).2

lemma inhabited_laws (s : Strict r) (S : Points) : (laws r S).Nonempty := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · rw [e,nil_law]; exact singleton_nonempty _
    obtain ⟨i,m,f⟩ := exists_free s ne
    obtain ⟨w,hw⟩ := ih _ (erase_ssubset m)
    exact ⟨i::w,(start s).mpr ⟨m,f,hw⟩⟩

lemma mass_pos (s : Strict r) (S : Points) : 0 < mass r S :=
  Nat.cast_pos.mpr (card_pos.mpr (inhabited_laws s S))

lemma split_mass (s : Strict r) (ne : S.Nonempty) :
    mass r S = ∑ i ∈ S, if Free r S i then mass r (S.erase i) else 0 := by
  rw [← sum_filter]
  simpa [mass,choices] using by_first s ne (fun _ => 1)


def first (r : Rel) (S : Points) (i : ℕ) :=
  if Free r S i then mass r (S.erase i) / mass r S else 0
def score (r : Rel) (S : Points) (F : Seq → ℚ) := (∑ w ∈ laws r S, F w) / mass r S

lemma first_eq (f : Free r S i) :
    first r S i = mass r (S.erase i) / mass r S := ite_eq_left f
lemma first_zero (f : ¬ Free r S i) : first r S i = 0 := ite_eq_right f

lemma first_nn (s : Strict r) (S : Points) (i : ℕ) : 0 ≤ first r S i := by
  unfold first
  split
  · exact (div_pos (mass_pos s _) (mass_pos s _)).le
  · exact le_rfl

lemma score_nn (s : Strict r) {F : Seq → ℚ} (h : ∀ w ∈ laws r S, 0 ≤ F w) :
    0 ≤ score r S F := div_nonneg (sum_nonneg h) (mass_pos s _).le

lemma score_mul (s : Strict r) (S : Points) (F : Seq → ℚ) :
    score r S F * mass r S = ∑ w ∈ laws r S, F w :=
  div_mul_cancel₀ _ (mass_pos s _).ne'

lemma dist (s : Strict r) (ne : S.Nonempty) : ∑ i ∈ S, first r S i = 1 := by
  apply mul_right_cancel₀ (mass_pos s S).ne'
  rw [sum_mul,one_mul]
  conv_rhs => rw [split_mass s ne]
  refine sum_congr rfl fun i _ => ?_
  by_cases f : Free r S i
  · rw [first_eq f,div_mul_cancel₀ _ (mass_pos s _).ne',ite_eq_left f]
  · rw [first_zero f,zero_mul,ite_eq_right f]

lemma partition (s : Strict r) (ne : S.Nonempty) (F : Seq → ℚ) :
    score r S F = ∑ i ∈ S, first r S i * score r (S.erase i) (fun w => F (i::w)) := by
  apply mul_right_cancel₀ (mass_pos s S).ne'
  rw [score_mul s,by_first s ne,choices,sum_filter,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases f : Free r S i
  · rw [ite_eq_left f,first_eq f,mul_comm (_ / _),mul_assoc,div_mul_cancel₀ _ (mass_pos s _).ne',
      score_mul s]
  · rw [ite_eq_right f,first_zero f,zero_mul,zero_mul]

end
end OrderWords
