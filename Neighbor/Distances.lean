module

public import Neighbor.Mean

@[expose] public section

/-! The two signed distances at a crossing of the chains. -/
namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}

def mean (x : α) := avg (Ext univ) (fun l => (l.idxOf x : ℤ))

theorem law (a b : α) :
    chance a b = ((ahead a b).card : ℝ) / (Ext (univ : Finset α)).card := by
  simp only [chance,wins,E,Int.cast_natCast]

theorem total (ne : x ≠ y) : chance x y + chance y x = 1 := by
  have d : Disjoint (ahead x y) (ahead y x) :=
    disjoint_left.mpr fun _ h g => (mem_filter.mp h).2.asymm (mem_filter.mp g).2
  have e : ahead x y ∪ ahead y x = Ext univ := by
    ext l
    simp only [ahead,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    intro hl
    exact (lt_or_gt_of_ne ((inj hl).ne ne)).imp (fun h => ⟨hl,h⟩) (fun h => ⟨hl,h⟩)
  rw [law,law,←add_div,←Nat.cast_add,←card_union_of_disjoint d,e]
  exact div_self (Nat.cast_pos.mpr (card_pos.mpr (ext_nonempty _)) : (0:ℝ) < _).ne'

theorem adjacent_move (hl : l ∈ Ext univ) (gap : l.idxOf x + 1 = l.idxOf y)
    (inc : ¬ x ≤ y) : l.map (Equiv.swap x y) ∈ ahead y x := by
  let s := Equiv.swap x y
  have nd := (mem_ext.mp hl).1.nodup
  have p : ∀ a : α, (l.map s).idxOf (s a) = l.idxOf a := by
    intro a
    have i := List.idxOf_lt_length_of_mem (mem hl a)
    have h := (nd.map s.injective).idxOf_getElem (l.idxOf a) (by simpa using i)
    rwa [List.getElem_map,List.getElem_idxOf] at h
  have t : (l.map s).idxOf y < (l.map s).idxOf x := by
    have px := p x
    have py := p y
    simp only [s,Equiv.swap_apply_left,Equiv.swap_apply_right] at px py ⊢
    omega
  apply mem_filter.mpr
  refine ⟨mem_ext.mpr ⟨List.pairwise_map.mpr ?_,?_⟩,t⟩
  · have r : l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt
      rwa [nd.idxOf_getElem,nd.idxOf_getElem]
    apply List.Pairwise.imp _ r
    intro a b h le
    have eq := one_order le hl
    have ax := (List.idxOf_inj (mem hl a) (y:=x))
    have ay := (List.idxOf_inj (mem hl a) (y:=y))
    have bx := (List.idxOf_inj (mem hl b) (y:=x))
    have byy := (List.idxOf_inj (mem hl b) (y:=y))
    simp only [Equiv.swap_apply_def] at le eq
    split at eq <;> split at eq <;> grind
  · ext a
    simp only [List.mem_toFinset,mem_univ,iff_true]
    exact List.mem_map.mpr ⟨s.symm a,mem hl _,s.apply_symm_apply a⟩

def leftX (A : Finset α) (x y : α) (l : List α) :=
  profile A false (chainIndex Aᶜ y) l x

def rightY (A : Finset α) (x y : α) (l : List α) :=
  profile Aᶜ true (1 - (chainIndex A x : ℤ)) l y

theorem crossing (A : Finset α) (x y : α) (l : List α) :
    leftX A x y l + rightY A x y l = (l.idxOf y : ℤ) - l.idxOf x + 1 := by
  simp only [leftX,rightY,profile,signVal,Bool.false_eq_true,↓reduceIte,slot]
  ring

theorem side (ch : Two A) (hx : x ∈ A) (hy : y ∈ Aᶜ) (hl : l ∈ Ext univ) :
    (l.idxOf y < l.idxOf x ↔ leftX A x y l ≤ 0) ∧
    (l.idxOf y < l.idxOf x ↔ rightY A x y l ≤ 0) := by
  have dis : x ≠ y := fun e => mem_compl.mp hy (e ▸ hx)
  have neq := (inj hl).ne dis
  have u := (coordinate ch hl hx).2.2 _ hy
  have ch' : Two Aᶜ := ⟨ch.second,by rw [compl_compl];exact ch.first⟩
  have v := (coordinate ch' hl hy).2.2 x (by rwa [compl_compl])
  rw [compl_compl] at v
  simp only [leftX,rightY,profile,signVal,Bool.false_eq_true,↓reduceIte]
  omega

theorem small_first (ch : Two A) (hx : x ∈ A) (hy : y ∈ Aᶜ) (inc : ¬ x ≤ y) :
    ((atLevel (Ext univ) (leftX A x y) 1).card:ℝ) / (Ext (univ : Finset α)).card ≤ 1/2 ∨
    ((atLevel (Ext univ) (rightY A x y) 1).card:ℝ) / (Ext (univ : Finset α)).card ≤ 1/2 := by
  let S := Ext (univ : Finset α)
  let L := atLevel S (leftX A x y) 1
  let T := atLevel S (rightY A x y) 1
  have u : (L ∩ T).card ≤ (ahead y x).card := by
    apply card_le_card_of_injOn (List.map (Equiv.swap x y)) _
      (List.map_injective_iff.mpr (Equiv.swap x y).injective).injOn
    intro l hl
    obtain ⟨i,j⟩ := mem_inter.mp hl
    obtain ⟨m,e⟩ := mem_filter.mp i
    have f := (mem_filter.mp j).2
    exact adjacent_move m (by have := crossing A x y l;omega) inc
  have d : Disjoint (L ∪ T) (ahead y x) := by
    apply disjoint_left.mpr
    intro l a b
    obtain ⟨m,h⟩ := mem_filter.mp b
    have w := (side ch hx hy m).1.mp h
    have z := (side ch hx hy m).2.mp h
    rcases mem_union.mp a with e|e <;> have := (mem_filter.mp e).2 <;> omega
  have s : L ∪ T ∪ ahead y x ⊆ S :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have w := card_le_card s
  rw [card_union_of_disjoint d] at w
  have q := card_union_add_card_inter L T
  have le : (L.card:ℝ) + T.card ≤ S.card := by exact_mod_cast (show L.card + T.card ≤ S.card by omega)
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ext_nonempty _))
  change (L.card:ℝ)/S.card ≤ 1/2 ∨ (T.card:ℝ)/S.card ≤ 1/2
  rw [div_le_iff₀ p,div_le_iff₀ p]
  by_contra! h
  linarith

theorem combined (A : Finset α) (x y : α) :
    avg (Ext univ) (leftX A x y) + avg (Ext univ) (rightY A x y) = mean y - mean x + 1 := by
  let S := Ext (univ : Finset α)
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ext_nonempty _))
  have eq : ∀ l : List α, (leftX A x y l : ℝ) + rightY A x y l =
      ((l.idxOf y:ℤ):ℝ) - ((l.idxOf x:ℤ):ℝ) + 1 :=
    fun l => by exact_mod_cast crossing A x y l
  unfold mean avg
  rw [←add_div,←sum_add_distrib, sum_congr rfl (fun l _ => eq l),
    sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,add_div,sub_div,
    div_self p.ne']

theorem separation (ch : Two A) (hx : x ∈ A) (hy : y ∈ Aᶜ)
    (inc : ¬ x ≤ y) (q : chance y x ≤ 7/20) : mean x + 1/100 ≤ mean y := by
  have E : upto (Ext univ) (leftX A x y) 0 = ahead y x := by
    ext l
    simp only [upto,ahead,mem_filter]
    exact and_congr_right fun h => (side ch hx hy h).1.symm
  have D : upto (Ext univ) (rightY A x y) 0 = ahead y x := by
    ext l
    simp only [upto,ahead,mem_filter]
    exact and_congr_right fun h => (side ch hx hy h).2.symm
  have ch' : Two Aᶜ := ⟨ch.second,by rw [compl_compl];exact ch.first⟩
  have lc₁ : ConcaveCounts (Ext univ) (leftX A x y) := tails ch hx _ _
  have lc₂ : ConcaveCounts (Ext univ) (rightY A x y) := tails ch' hy _ _
  rw [law] at q
  obtain ⟨u,v⟩ := mean_bounds lc₁ (ext_nonempty _) (by rwa [count,E])
  obtain ⟨a,b⟩ := mean_bounds lc₂ (ext_nonempty _) (by rwa [count,D])
  have e := combined A x y
  rcases small_first ch hx hy inc with l|l
  · linarith only [e,v l,a]
  · linarith only [e,b l,u]

theorem mean_mono (h : x < y) : mean x + 1 ≤ mean y := by
  let S := Ext (univ : Finset α)
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ext_nonempty _))
  have z : (∑ l ∈ S, (((l.idxOf x:ℤ):ℝ) + 1)) ≤ ∑ l ∈ S, ((l.idxOf y:ℤ):ℝ) := by
    apply sum_le_sum
    intro l hl
    exact_mod_cast (show l.idxOf x + 1 ≤ l.idxOf y from respects hl h)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at z
  have v := div_le_div_of_nonneg_right z p.le
  rwa [add_div,div_self p.ne'] at v

/-- All pairs below the cutoff point in the direction of their means.
The displayed separation leaves room for errors in the ordering. -/
theorem oriented (w : WidthLE2 α) (ne : x ≠ y) (q : chance y x ≤ 7/20) :
    mean x + 1/100 ≤ mean y := by
  by_cases le : x ≤ y
  · linarith only [mean_mono (lt_of_le_of_ne le ne)]
  have lt : 0 < chance x y := by linarith only [total ne,q]
  obtain ⟨l,hl,e⟩ := occurs le_rfl lt
  have rev : ¬ y ≤ x := fun t => e.not_ge (one_order t hl)
  obtain ⟨B,h⟩ := w.two
  by_cases bx : x ∈ B <;> by_cases byy : y ∈ B
  · exact ((h.first bx byy).elim le rev).elim
  · exact separation h bx (mem_compl.mpr byy) le q
  · have c : Two Bᶜ := ⟨h.second,by rw [compl_compl];exact h.first⟩
    exact separation c (mem_compl.mpr bx) (by rwa [compl_compl]) le q
  exact ((h.second (mem_compl.mpr bx) (mem_compl.mpr byy)).elim le rev).elim

end
end Neighbor

