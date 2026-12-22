module

public import Neighbor.Interior

@[expose] public section

/-! Sharp neighbor bounds, with ties in the listing broken arbitrarily.
All probabilities in this file are computed from the uniform distribution
on the finite set of linear extensions. -/
namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}

variable {r : α → ℕ} {a b : α} {d : ℝ}

def GoodList (r : α → ℕ) : Prop :=
  Function.Injective r ∧ ∀ a b, Next r a b → mean a < mean b + 1/100

def ByMean (r : α → ℕ) : Prop :=
  Function.Injective r ∧ ∀ a b, r a < r b → mean a ≤ mean b

def Near (r : α → ℕ) (d : ℝ) : Prop :=
  ∃ a b, Next r a b ∧ d < chance a b ∧ d < chance b a

theorem ByMean.good (h : ByMean r) : GoodList r :=
  ⟨h.1,fun a b e => by linarith only [h.2 a b e.1]⟩

theorem approximate (g : α → ℝ) (err : ∀ a, |g a - mean a| < 1/200)
    (injr : Function.Injective r) (order : ∀ a b, r a < r b → g a ≤ g b) : GoodList r := by
  refine ⟨injr,?_⟩
  intro a b e
  have v := (abs_lt.mp (err a)).1
  have z := (abs_lt.mp (err b)).2
  linarith only [v,z,order a b e.1]

theorem sorted_exists (α : Type*) [PartialOrder α] [DecidableEq α] [Fintype α] :
    ∃ r : α → ℕ, ByMean r := by
  let S := Ext (univ : Finset α)
  let k := fun a => ∑ l ∈ S, (l.idxOf a:ℤ)
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ext_nonempty _))
  have eq (a : α) : mean a = (k a:ℝ)/S.card := by
    unfold mean avg k
    rw [Int.cast_sum]
  have lt (a b : α) (h : mean a < mean b) : k a < k b := by
    rw [eq,eq,div_lt_div_iff_of_pos_right p] at h
    exact_mod_cast h
  obtain ⟨l,hl⟩ := ext_nonempty (univ : Finset α)
  obtain ⟨m,hm,sorted⟩ := arrange hl k (fun a b e => (lt a b (by linarith [mean_mono e])).le)
  refine ⟨m.idxOf,inj hm,?_⟩
  intro a b ab
  exact le_of_not_gt fun h => ab.asymm (sorted b a (lt b a h))

theorem no_jump (w : WidthLE2 α) (g : GoodList r) (small : ¬ Near r (7/20)) :
    StrictMono r ∧ (∀ a b, r a < r b → chance b a ≤ 7/20) ∧ ByMean r := by
  have steps : ∀ a b, Next r a b → chance b a ≤ 7/20 := by
    intro a b n
    by_contra! h
    have low : chance a b ≤ 7/20 := le_of_not_gt (fun z => small ⟨a,b,n,z,h⟩)
    have ne : b ≠ a := fun e => n.1.ne (congrArg r e.symm)
    exact (g.2 a b n).not_ge (oriented w ne low)
  have inc : ∀ a b, r a < r b → mean a < mean b := by
    intro a b h
    generalize e : r b - r a = n
    induction n using Nat.strong_induction_on generalizing a b with
    | ind n ih =>
      by_cases q : ∃ c, r a < r c ∧ r c < r b
      · obtain ⟨c,ac,cb⟩ := q
        exact (ih (r c - r a) (by omega) _ _ ac rfl).trans
          (ih (r b - r c) (by omega) _ _ cb rfl)
      have ne : a ≠ b := fun u => h.ne (congrArg r u)
      linarith only [oriented w ne (steps a b ⟨h,q⟩)]
  have strict : StrictMono r := by
    intro a b h
    apply lt_of_le_of_ne _ (g.1.ne h.ne)
    exact le_of_not_gt (fun v => by linarith only [mean_mono h,inc b a v])
  exact ⟨strict,(local_test strict (by norm_num : (0:ℝ) ≤ 7/20)).mpr
    (fun a b t => steps a b (terminal_next w strict t)),g.1,fun a b h => (inc a b h).le⟩

theorem Near.pair (p : Near r d) : HasPair α d := by
  obtain ⟨a,b,n,x,y⟩ := p
  exact ⟨a,b,fun e => n.1.ne (congrArg r e),x,y⟩

theorem Near.weaken {c : ℝ} (p : Near r d) (le : c ≤ d) : Near r c := by
  obtain ⟨a,b,n,x,y⟩ := p
  exact ⟨a,b,n,le.trans_lt x,le.trans_lt y⟩

/-- If all neighbors are at most 7/20, each nonadjacent incomparable
pair is strictly improved by a pair of neighbors in its own interval. -/
theorem improve (w : WidthLE2 α) (g : GoodList r) (small : ¬ Near r (7/20))
    (ab : r a < r b) (no : ¬ a ≤ b) (gap : ¬ Next r a b) :
    ∃ u v, r a ≤ r u ∧ r v ≤ r b ∧ Next r u v ∧
      min (chance a b) (chance b a) < min (chance u v) (chance v u) := by
  obtain ⟨h,q,_⟩ := no_jump w g small
  obtain ⟨u,v,au,vb,t,_,p⟩ := shrink h ab no
  have s := p fun d => gap (terminal_next w h d)
  have l : chance b a < chance v u := by rw [law,law];exact chance_lt s
  have e : u ≠ v := fun f => t.1.ne (congrArg r f)
  have z : chance v u ≤ chance u v := by linarith only [total e,q u v t.1]
  exact ⟨u,v,au,vb,terminal_next w h t,by rw [min_eq_right z];exact (min_le_right _ _).trans_lt l⟩

/-- Exact recovery, simultaneously at every threshold up to 7/20. -/
theorem transfer (w : WidthLE2 α) (g : GoodList r) (pos : 0 ≤ d) (low : d ≤ 7/20) :
    Near r d ↔ HasPair α d := by
  refine ⟨Near.pair,?_⟩
  intro pair
  by_contra small
  obtain ⟨h,q,_⟩ := no_jump w g (fun z => small (z.weaken low))
  have u : ∀ i j, r i < r j → chance j i ≤ d := by
    apply (local_test h pos).mpr
    intro i j t
    by_contra! lt
    have m : i ≠ j := fun e => t.1.ne (congrArg r e)
    exact small ⟨i,j,terminal_next w h t,by linarith only [total m,q i j t.1,low],lt⟩
  obtain ⟨a,b,ne,x,y⟩ := pair
  rcases lt_or_gt_of_ne (g.1.ne ne) with l|l
  · exact y.not_ge (u _ _ l)
  · exact x.not_ge (u _ _ l)

/-- Classification at the optimal gap threshold. -/
theorem gap_iff (w : WidthLE2 α) (g : GoodList r) :
    Near r lam ↔ ¬ Pagoda α :=
  (transfer w g (by linarith [lam_bounds.1]) (by linarith [lam_bounds.2])).trans
    (Balance.gap_iff α w)

/-- Exact equality for nonchains at one third. -/
theorem third_iff (w : WidthLE2 α) (g : GoodList r) (nc : Nonchain α) :
    (¬ Near r (1/3)) ↔ Pagoda α := by
  constructor
  · intro h
    by_contra n
    exact h (((gap_iff w g).mpr n).weaken (by linarith [lam_bounds.1]))
  intro p h
  exact (lt_irrefl (1/3:ℝ)) ((Balance.third_iff α w nc _ p).mp h.pair)

def Guarantee (d : ℝ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [DecidableEq α] [Fintype α], WidthLE2 α → ¬ Pagoda α →
    ∀ r : α → ℕ, GoodList r → Near r d

def MeanGuarantee (d : ℝ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [DecidableEq α] [Fintype α], WidthLE2 α → ¬ Pagoda α →
    ∀ r : α → ℕ, ByMean r → Near r d

/-- Optimal even if only exact means are allowed, for arbitrary tie breaking. -/
theorem sharp (d : ℝ) :
    (Guarantee d ↔ d ≤ (10999528681 - 3105 * Real.sqrt 433) / 31531330288) ∧
    (MeanGuarantee d ↔ d ≤ (10999528681 - 3105 * Real.sqrt 433) / 31531330288) := by
  have a : Guarantee d → MeanGuarantee d :=
    fun h α _ _ _ w ex r g => h α w ex r g.good
  have b : MeanGuarantee d → UniformGuarantee d := by
    intro h α _ _ _ w ex
    obtain ⟨r,g⟩ := sorted_exists α
    exact (h α w ex r g).pair
  have c : d ≤ lam → Guarantee d := fun l α _ _ _ w ex r g =>
    ((gap_iff w g).mpr ex).weaken l
  exact ⟨⟨fun h => (sharp_gap d).mp (b (a h)),c⟩,⟨fun h => (sharp_gap d).mp (b h),a ∘ c⟩⟩

end
end Neighbor

