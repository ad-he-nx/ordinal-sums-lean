module

public import PreprintProofs.Aigner.Blocks

@[expose] public section

/-!
A strict majority of at least two thirds orders the points of a weakly
balanced poset. At the endpoint a three-cycle would require the three
minority events to partition the extensions. A prescribed ordering of
the three points gives an extension in two of these events.
-/
namespace Aigner.Majority
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {a b c : P}

/-- Orient a pair towards the point that usually comes later. -/
def wins (a b : P) := a ≠ b ∧ prob P b a ≤ 1/3

lemma either (weak : AtMost P (1/3)) (ne : a ≠ b) : wins a b ∨ wins b a := by
  rcases min_le_iff.mp (weak a b ne) with h|h
  · exact .inr ⟨ne.symm,h⟩
  · exact .inl ⟨ne,h⟩

lemma wins.opposite (u : wins a b) : ¬ wins b a := by
  intro v
  linarith only [prob_sum u.1,u.2,v.2]

lemma order_wins (lt : a < b) : wins a b :=
  ⟨lt.ne,(prob_reverse lt.le).trans_le (by norm_num)⟩

lemma wins.not_le (u : wins a b) : ¬ b ≤ a :=
  fun l => u.opposite (order_wins (lt_of_le_of_ne l u.1.symm))

lemma cover (ab : a ≠ b) (bc : b ≠ c) :
    extensions P ⊆ (before b a ∪ before c b) ∪ before a c := by
  intro f hf
  by_cases ba : f b < f a
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hf,ba⟩))
  by_cases cb : f c < f b
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hf,cb⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨hf,
    (lt_of_le_of_ne (le_of_not_gt ba) (f.injective.ne ab)).trans
      (lt_of_le_of_ne (le_of_not_gt cb) (f.injective.ne bc))⟩)

lemma cycle_free (u : wins a b) (v : wins b c) (w : wins c a) : ¬ a ≤ b := by
  intro ab
  have none : before b a = ∅ := by
    refine eq_empty_of_forall_notMem fun f h => ?_
    obtain ⟨m,l⟩ := mem_before.mp h
    exact l.not_ge (m.monotone ab)
  have size := card_le_card (cover u.1 v.1)
  rw [none,empty_union] at size
  have eq := card_union_le (before c b) (before a c)
  have l := at_most_third v.2
  have r := at_most_third w.2
  have p := extensions_pos P
  omega

lemma no_cycle (u : wins a b) (v : wins b c) (w : wins c a) : False := by
  have ab := cycle_free u v w
  have bc := cycle_free v w u
  have h : ¬ @LE.le P (reinforce c b bc).toLE a b := by
    change ¬ (a ≤ b ∨ (a ≤ c ∧ b ≤ b))
    exact fun l => l.elim ab (fun p => w.not_le p.1)
  obtain ⟨f,hf,ba⟩ := @precedes P _ (reinforce c b bc) b a h
  have mono := (@mem_extensions P _ (reinforce c b bc) f).mp hf
  have advance (i j : P) (l : i ≤ j ∨ (i ≤ c ∧ b ≤ j)) : f i ≤ f j := by
    let _ := reinforce c b bc
    exact mono.monotone l
  have cb : f c < f b :=
    lt_of_le_of_ne (advance _ _ (.inr ⟨le_rfl,le_rfl⟩)) (f.injective.ne v.1.symm)
  have m : StrictMono f := by
    intro x y lt
    exact lt_of_le_of_ne (advance _ _ (.inl lt.le)) (f.injective.ne lt.ne)
  have pos : 0 < (before b a ∩ before c b).card :=
    card_pos.mpr ⟨f,mem_inter.mpr ⟨mem_before.mpr ⟨m,ba⟩,mem_before.mpr ⟨m,cb⟩⟩⟩
  have all := card_le_card (cover u.1 v.1)
  have le := card_union_le (before b a ∪ before c b) (before a c)
  have overlap := card_union_add_card_inter (before b a) (before c b)
  have e := at_most_third u.2
  have l := at_most_third v.2
  have r := at_most_third w.2
  omega

lemma trans (weak : AtMost P (1/3)) (u : wins a b) (v : wins b c) : wins a c := by
  have ne : a ≠ c := by rintro rfl; exact u.opposite v
  exact (either weak ne).resolve_right (no_cycle u v)

def predecessors (v : P) := univ.filter (fun u => wins u v)
def index (v : P) := (predecessors v).card+1

lemma less (weak : AtMost P (1/3)) (u : wins a b) : index a < index b := by
  apply Nat.succ_lt_succ
  apply card_lt_card
  constructor
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,trans weak (mem_filter.mp hj).2 u⟩
  · intro sub
    have h := sub (show a ∈ predecessors b from mem_filter.mpr ⟨mem_univ _,u⟩)
    exact (mem_filter.mp h).2.1 rfl

lemma distinct (weak : AtMost P (1/3)) : Function.Injective (index (P:=P)) := by
  intro a b eq
  by_contra ne
  exact (either weak ne).elim (fun u => (less weak u).ne eq)
    (fun u => (less weak u).ne eq.symm)

lemma inversion (weak : AtMost P (1/3)) (lt : index a < index b) :
    prob P b a ≤ 1/3 := by
  have ne : a ≠ b := fun e => lt.ne (congrArg index e)
  exact ((either weak ne).resolve_right (fun v => lt.asymm (less weak v))).2

lemma bounded (x : P) : index x ≤ Fintype.card P := by
  rw [index,← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun h => (mem_filter.mp (h (mem_univ x))).2.1 rfl⟩

def ranking (weak : AtMost P (1/3)) : Ranks P := by
  let g (x : P) : Fin (Fintype.card P) := ⟨(predecessors x).card,bounded x⟩
  have inj : Function.Injective g := fun _ _ e =>
    distinct weak (congrArg Nat.succ (congrArg Fin.val e))
  exact Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨inj,(Fintype.card_fin _).symm⟩)

lemma label (weak : AtMost P (1/3)) (x : P) :
    (ranking weak x).val+1 = index x := rfl

/-- A rank assignment respecting every comparison of probability at
least two thirds. This includes the equality case. -/
theorem exists_order (weak : AtMost P (1/3)) :
    ∃ f ∈ extensions P, ∀ u v, f u < f v → prob P v u ≤ 1/3 := by
  refine ⟨ranking weak,mem_extensions.mpr ?_,?_⟩
  · intro u v lt
    exact Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ (less weak (order_wins lt)))
  · intro u v lt
    exact inversion weak (Nat.succ_lt_succ (Fin.lt_def.mp lt))

end
end Aigner.Majority
