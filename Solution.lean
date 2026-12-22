module

public import NeighborBalance
public import Independent.Start
public import Independent.UpperRank

/-!
# Ordinal sums and the equality case of the 1/3–2/3 conjecture

The insertion theorem concerns each final ordinal summand, including the
whole order. In that summand a point with at most one strict predecessor
cannot belong to an antichain of size three. Width at most two is a special
case. The estimates on a specified opening have no width hypothesis.
The second part treats consecutive comparisons in width two and
determines which comparisons are indispensable in arbitrary width.
-/
@[expose] public section
namespace Insertion
open scoped Classical
noncomputable section
/-- A rank assignment, starting at zero. -/
abbrev OrderRank (P : Type) [Fintype P] := P ≃ Fin (Fintype.card P)
/-- All order-preserving rank assignments, with each counted once. -/
def extensions (P : Type) [Fintype P] [PartialOrder P] : Finset (OrderRank P) :=
  Finset.univ.filter fun f => StrictMono f
/-- The probability that u precedes v in a uniform linear extension. -/
def prob {P : Type} [Fintype P] [PartialOrder P] (u v : P) : ℚ :=
  (((extensions P).filter (fun f => f u < f v)).card : ℚ) / (extensions P).card
/-- Every distinct pair has a less likely order of probability at most one third. -/
def atMostThird (P : Type) [Fintype P] [PartialOrder P] :=
  ∀ u v : P, u ≠ v → min (prob u v) (prob v u) ≤ 1/3
/-- The maximum of the minority probabilities is one third. -/
def equality (P : Type) [Fintype P] [PartialOrder P] :=
  IsGreatest {d : ℚ | ∃ u v : P, u ≠ v ∧ d = min (prob u v) (prob v u)} (1/3)
/-- Ordinal sums of singletons and triples having one comparable pair.
The list covers each point once and earlier blocks lie below later ones. -/
def blocks (P : Type) [PartialOrder P] :=
  ∃ B : List (List P),
    B.flatten.Nodup ∧ (∀ u : P, u ∈ B.flatten) ∧
    B.Pairwise (fun i j => ∀ x ∈ i, ∀ y ∈ j, x < y) ∧
    ∀ b ∈ B, (∃ x : P, b = [x]) ∨
      ∃ x y z : P, b = [x,y,z] ∧ x < z ∧ ¬ x < y ∧ ¬ y < x ∧ ¬ y < z ∧ ¬ z < y
/-- In every final ordinal summand R, each member a of a three-point
antichain has at least two distinct strict predecessors in R. -/
def twoBelow (P : Type) [PartialOrder P] :=
  ∀ R : P → Prop, (∀ u v, ¬ R u → R v → u < v) →
    ∀ a b c, R a → R b → R c →
    ¬ a ≤ b → ¬ b ≤ a → ¬ a ≤ c → ¬ c ≤ a → ¬ b ≤ c → ¬ c ≤ b →
    ∃ p q, R p ∧ R q ∧ p ≠ q ∧ p < a ∧ q < a
/-- Width at most two, stated by excluding a three-element antichain. -/
def narrow (P : Type) [PartialOrder P] :=
  ∀ a b c : P, ¬ a ≤ b → ¬ b ≤ a → ¬ a ≤ c → ¬ c ≤ a → ¬ b ≤ c → ¬ c ≤ b → False
/-- Membership in the remainder. -/
def remains {P : Type} (x y z v : P) := v ≠ x ∧ v ≠ y ∧ v ≠ z
/-- The order left after deleting the specified triple. -/
abbrev Rest {P : Type} (x y z : P) := Subtype (remains x y z)
/-- The two rank assignments agree on comparisons in the remainder. -/
def induces {P : Type} [Fintype P] {x y z : P}
    (f : OrderRank P) (g : OrderRank (Rest x y z)) :=
  ∀ u v : Rest x y z, g u < g v ↔ f u.val < f v.val
/-- Run length before the first successor of c in the remainder.
There is one legal insertion slot more than the length of the run. -/
def run {P : Type} [Fintype P] [PartialOrder P] {x y z : P} (c : P)
    (g : OrderRank (Rest x y z)) : ℕ :=
  (Finset.univ.filter (fun j : Fin (Fintype.card (Rest x y z)+1) =>
    ∀ u : Rest x y z, c < u.val → j.val ≤ (g u).val)).card - 1
/-- Sum of the run lengths over the uniform sample space on the remainder. -/
def total {P : Type} [Fintype P] [PartialOrder P] (x y z c : P) :=
  ∑ g ∈ extensions (Rest x y z), run c g
/-- Mean run length before the first successor of z. -/
def t {P : Type} [Fintype P] [PartialOrder P] (x y z : P) : ℚ :=
  (total x y z z : ℚ) / (extensions (Rest x y z)).card
/-- Expected one-based rank. -/
def meanRank {P : Type} [Fintype P] [PartialOrder P] (u : P) : ℚ :=
  ((∑ f ∈ extensions P, ((f u).val+1)) : ℕ) / ((extensions P).card : ℚ)
/-- The opening in the insertion argument. After x, only y or z can
come next. The last two conditions concern comparison probabilities. -/
def opening {P : Type} [Fintype P] [PartialOrder P] (x y z : P) :=
  x ≠ y ∧ x < z ∧ y ≠ z ∧ (∀ v, ¬ v < x) ∧ (∀ v, ¬ v < y) ∧
  (∀ v, v ≠ x → v ≠ y → v ≠ z → ∃ w, w ≠ x ∧ w < v) ∧
  prob y x ≤ 1/3 ∧ prob z y ≤ 1/3
/-- Position in the majority order, counted from one. -/
def majorityIndex {P : Type} [Fintype P] [PartialOrder P] (v : P) :=
  (Finset.univ.filter (fun u => u ≠ v ∧ prob v u ≤ 1/3)).card + 1
/-- Maximum cardinality of an antichain. -/
def width (P : Type) [Fintype P] [PartialOrder P] :=
  (Finset.univ.filter fun A : Finset P => IsAntichain (· ≤ ·) (A : Set P)).sup Finset.card

variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

private theorem openingFacts (h : opening x y z) :
    Aigner.Opening x y z ∧ Aigner.EqualStarts x y z := by
  obtain ⟨xy,xz,yz,mx,my,other,p,q⟩ := h
  have o : Aigner.Opening x y z := ⟨xy,xz,yz,mx,my,other⟩
  exact ⟨o,o.equal_starts p q⟩

private theorem majority_eq (v : P) : majorityIndex v = Aigner.Majority.index v := by
  unfold majorityIndex Aigner.Majority.index Aigner.Majority.predecessors
  congr 2
  ext u
  simp only [Finset.mem_filter]
  rfl
/-- For a finite nonchain satisfying the stated condition on final
summands, the weak bound, equality and the block description coincide. -/
theorem classification (d : twoBelow P) (nc : ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a) :
    (atMostThird P ↔ equality P) ∧ (equality P ↔ blocks P) := by
  exact Aigner.Front.classify d nc
/-- Aigner's equality theorem for width two. -/
theorem width_two (n : narrow P) (nc : ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a) :
    (atMostThird P ↔ equality P) ∧ (equality P ↔ blocks P) := by
  exact classification (Aigner.Front.Narrow.twoBelow n) nc
/-- The converse comparison count needs no restriction on the width. -/
theorem incomparable_third (d : blocks P) (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    min (prob x y) (prob y x) = 1/3 := by
  exact Aigner.Decomposes.incomparable (P:=P) d xy yx
/-- The sizes of the two runs agree in total. Each remainder extension
admits three basic insertions, two further families counted by the first
run, and one counted by the second. -/
theorem insertion_count (h : opening x y z) :
    total x y z z = total x y z y ∧
    (extensions P).card = 3 * ((extensions (Rest x y z)).card + total x y z z) ∧
    ∀ g ∈ extensions (Rest x y z),
      ((extensions P).filter (fun f => induces f g)).card =
        3 + 2 * run z g + run y g := by
  obtain ⟨o,e⟩ := openingFacts h
  exact ⟨Aigner.Runs.equal_runs o e,Aigner.Runs.size o e,
    fun _ hg => Aigner.Runs.weight o e hg⟩
/-- Bounds for the three original mean ranks and the common run mean. -/
theorem rank_bounds (h : opening x y z) :
    t x y z ≤ 1 ∧ meanRank x = 4/3 ∧ meanRank y ≤ 2+t x y z/3 ∧
      meanRank z ≤ 8/3+2*t x y z/3 := by
  obtain ⟨o,e⟩ := openingFacts h
  exact ⟨Aigner.Runs.t_le_one o e,Aigner.Runs.rank_bounds o e⟩
/-- Deleting the opening decreases the mean rank of every remaining
point by at least two, comparing the uniform laws on the two orders. -/
theorem rank_drop (h : opening x y z) (u : Rest x y z) :
    2 + meanRank u ≤ meanRank u.val := by
  obtain ⟨o,e⟩ := openingFacts h
  exact Aigner.Runs.rank_drop o e u
/-- A zero mean forces the triple to be an initial ordinal summand. -/
theorem zero_split (h : opening x y z) (hz : t x y z = 0) :
    ∀ v : Rest x y z, x < v.val ∧ y < v.val ∧ z < v.val := by
  obtain ⟨o,e⟩ := openingFacts h
  exact fun v => Aigner.Runs.splits o e hz v.val v.property
/-- Under the weak balance bound a positive run mean forces three
distinct minima in the remainder. Two miss the same point of the opening. -/
theorem three_minima (h : opening x y z) (b : atMostThird P) (ht : 0 < t x y z) :
    ∃ c d : P, ((c = z ∧ d = y) ∨ (c = y ∧ d = z)) ∧
      ∃ u v w : Rest x y z, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ((∀ a, ¬ a < u) ∧ ¬ c < u.val) ∧
        ((∀ a, ¬ a < v) ∧ ¬ c < v.val) ∧
        ((∀ a, ¬ a < w) ∧ ¬ d < w.val) := by
  obtain ⟨o,e⟩ := openingFacts h
  exact Aigner.Runs.three_candidates o e b ht
/-- At the weak bound there is a linear extension which agrees with every
pairwise majority, including those of size exactly two thirds. -/
theorem majority_order (b : atMostThird P) :
    ∃ f ∈ extensions P, ∀ u v, f u < f v → prob v u ≤ 1/3 := by
  exact Aigner.Majority.exists_order b
/-- If every point in an upper set has at least k strict predecessors in P,
restriction to that upper set lowers each mean rank by at least k. The
two expectations use uniform extensions of their respective orders. -/
theorem upper_rank (R : P → Prop) (upper : ∀ a b, R a → a < b → R b)
    (k : ℕ) (pred : ∀ v, R v → k ≤ (Finset.univ.filter (fun a => a < v)).card)
    (u : Subtype R) : (k : ℚ) + meanRank u ≤ meanRank u.val := by
  exact Aigner.Deletion.upper_rank R upper k pred u
/-- The opening fixes the first three labels in the majority order. -/
theorem opening_labels (b : atMostThird P) (h : opening x y z) :
    majorityIndex x = 1 ∧ majorityIndex y = 2 ∧ majorityIndex z = 3 := by
  rw [majority_eq,majority_eq,majority_eq]
  obtain ⟨o,e⟩ := openingFacts h
  exact Aigner.Majority.first_indices b o e
/-- If the first two majority labels are the only minima and at most one
point has sole predecessor x, such a point exists and has label three. -/
theorem one_child (b : atMostThird P) (ix : majorityIndex x = 1) (iy : majorityIndex y = 2)
    (m : ∀ v, (∀ a, ¬ a < v) ↔ v = x ∨ v = y)
    (few : ∀ u v, (∀ a, a < u ↔ a = x) → (∀ a, a < v ↔ a = x) → u = v) :
    ∃ z, majorityIndex z = 3 ∧ (∀ a, a < z ↔ a = x) ∧ opening x y z := by
  rw [majority_eq] at ix iy
  obtain ⟨z,k,o,e⟩ := Aigner.Majority.single_child b (x:=x) (y:=y) ix iy m few
  exact ⟨z,(majority_eq z).trans k,fun a => ⟨Aigner.Runs.zpred o e a,fun q => q.symm ▸ o.xz⟩,
    o.xy,o.xz,o.yz,o.min₁,o.min₂,o.other,e.two.le,e.oneThree.le⟩
/-- For nonchains under the final-summand hypothesis, the weak balance
bound forces width exactly two. -/
theorem width_conclusion (d : twoBelow P) (nc : ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a)
    (b : atMostThird P) : width P = 2 := by
  obtain ⟨B,_,cover,ord,parts⟩ := Aigner.Front.decompose (P:=P) d b
  refine Aigner.width_eq_two_of_blocks nc B cover ord ?_
  intro l m
  rcases parts l m with s|⟨u,v,w,e,lt,_⟩
  · exact .inl s
  · exact .inr ⟨u,v,w,e,lt⟩

end
end Insertion

namespace Consecutive
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [DecidableEq P] [Fintype P] {r : P → ℕ}
/-- All earlier elements respect the order. Repetitions are excluded. -/
def ordered (l : List P) := l.Pairwise (fun a b => ¬ b ≤ a)
/-- The linear extensions of P, represented here as lists. -/
def lists (P : Type) [PartialOrder P] [DecidableEq P] [Fintype P] :=
  (univ : Finset P).toList.permutations.toFinset.filter ordered
/-- Extensions with x before y. -/
def before (x y : P) := (lists P).filter (fun l => l.idxOf x < l.idxOf y)
/-- Probability of x before y under the uniform law. -/
def chance (x y : P) : ℝ :=
  ((before x y).card : ℤ) / (((lists P).card : ℤ) : ℝ)
/-- Mean position starting at zero. Adding one to every rank leaves the results unchanged. -/
def mean (x : P) : ℝ :=
  (∑ l ∈ lists P, ((l.idxOf x : ℤ) : ℝ)) / (lists P).card
/-- No antichain of three elements. -/
def thin (P : Type) [PartialOrder P] :=
  ∀ x y z : P, (x ≤ y ∨ y ≤ x) ∨ (x ≤ z ∨ z ≤ x) ∨ (y ≤ z ∨ z ≤ y)
/-- An initial ordinal summand, possibly empty or the whole poset. -/
def cut (I : Finset P) := ∀ ⦃x y⦄, x ∈ I → y ∉ I → x ≤ y
/-- Consecutive ordinal cuts bound a singleton or a chain of two plus an isolated point. -/
def exceptional (P : Type) [PartialOrder P] [DecidableEq P] :=
  ∀ I J : Finset P, cut I → cut J → I ⊂ J →
    (∀ S, cut S → I ⊂ S → S ⊂ J → False) →
    (J \ I).card = 1 ∨ ∃ x y z, J \ I = {x,y,z} ∧ x < y ∧
      ¬ x ≤ z ∧ ¬ z ≤ x ∧ ¬ y ≤ z ∧ ¬ z ≤ y
/-- Consecutive entries in the order specified by the injective labelling r. -/
def nextTo (r : P → ℕ) (x y : P) := r x < r y ∧ ¬ ∃ z, r x < r z ∧ r z < r y
/-- True means exact sorting. False allows a drop of less than 1/100 per step. -/
def sortedBy (exactOrder : Bool) (r : P → ℕ) :=
  Function.Injective r ∧ if exactOrder then ∀ x y, r x < r y → mean x ≤ mean y
    else ∀ x y, nextTo r x y → mean x < mean y + 1/100
/-- Both orders of some consecutive pair have probability strictly greater than d. -/
def exceeds (r : P → ℕ) (d : ℝ) :=
  ∃ x y, nextTo r x y ∧ d < chance x y ∧ d < chance y x
/-- Uniform guarantee outside the exceptional class for the specified sorting rule. -/
def guarantee (exactOrder : Bool) (d : ℝ) :=
  ∀ (P : Type) [PartialOrder P] [DecidableEq P] [Fintype P], thin P → ¬ exceptional P →
    ∀ r : P → ℕ, sortedBy exactOrder r → exceeds r d
/-- The optimal strict threshold is the same under either sorting rule. -/
theorem sharp (b : Bool) (d : ℝ) :
    guarantee b d ↔ d ≤ (10999528681 - 3105 * Real.sqrt 433) / 31531330288 := by
  have eq (Q : Type) [PartialOrder Q] [DecidableEq Q] :
      exceptional Q ↔ Balance.Pagoda Q := by
    constructor
    · exact fun h I J c => h I J c.left c.right c.strict c.gap
    · exact fun h I J l r s g => h I J ⟨l,r,s,g⟩
  unfold guarantee
  simp only [eq]
  cases b
  · exact (Neighbor.sharp d).1
  · exact (Neighbor.sharp d).2
/-- On nonchains there is always a consecutive pair with balance at least one third. -/
theorem third (w : thin P) (g : sortedBy false r) (nc : ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a) :
    ∃ a b, nextTo r a b ∧ 1/3 ≤ chance a b ∧ 1/3 ≤ chance b a := by
  exact Neighbor.third (r:=r) w g nc
/-- At every threshold up to 7/20 it suffices to inspect consecutive pairs. -/
theorem transfer (w : thin P) (g : sortedBy false r) (d : ℝ) (lo : 0 ≤ d) (hi : d ≤ 7/20) :
    exceeds r d ↔ ∃ x y : P, x ≠ y ∧ d < chance x y ∧ d < chance y x := by
  exact Neighbor.transfer (r:=r) w g lo hi
/-- If no consecutive balance exceeds 7/20, every maximizing pair is consecutive. -/
theorem maximizers (w : thin P) (g : sortedBy false r) (nc : ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a)
    (low : ¬ exceeds r (7/20)) {a b : P} (ab : r a < r b)
    (best : ∀ i j : P, i ≠ j → min (chance i j) (chance j i) ≤ min (chance a b) (chance b a)) :
    nextTo r a b := by
  exact Neighbor.every_maximizer (r:=r) (a:=a) (b:=b) w g nc low ab best
/-- An incomparable pair with both endpoints incomparable to every intervening point. -/
def requiredPair (r : P → ℕ) (a b : P) :=
  r a < r b ∧ ¬ a ≤ b ∧ ∀ z, r a < r z → r z < r b → ¬ a ≤ z ∧ ¬ z ≤ b
/-- Mass of extensions reversing this comparison. -/
def reversal (f : List P → ℝ) (a b : P) := ∑ l ∈ before b a, f l
/-- A positive probability law with strict majority order r. -/
def law (r : P → ℕ) (f : List P → ℝ) :=
  (∀ l ∈ lists P, 0 < f l) ∧ (∑ l ∈ lists P, f l) = 1 ∧
    ∀ i j, r i < r j → reversal f i j < 1/2
/-- All the minority probabilities are at most q. -/
def below (r : P → ℕ) (f : List P → ℝ) (q : ℝ) :=
  ∀ i j, r i < r j → reversal f i j ≤ q
/-- Sufficiency of a fixed set of queries for every such law. -/
def decides (r : P → ℕ) (q : ℝ) (ask : P → P → Prop) :=
  ∀ f g, law r f → law r g → (∀ i j, r i < r j → ask i j → reversal f i j = reversal g i j) →
    (below r f q ↔ below r g q)
/-- In any width a fixed query set suffices exactly when it contains all required pairs. -/
theorem minimal (h : StrictMono r) (inj : Function.Injective r) {q : ℝ}
    (l : 0 < q) (u : q < 1/2) (ask : P → P → Prop) :
    decides r q ask ↔ ∀ i j, requiredPair r i j → ask i j := by
  have eq (f : List P → ℝ) : law r f ↔ Neighbor.Admissible r f :=
    ⟨fun a => ⟨a.1,a.2.1,a.2.2⟩,fun a => ⟨a.positive,a.total,a.majority⟩⟩
  unfold decides
  simp only [eq]
  exact Neighbor.exact_tests h inj l u ask
/-- Number of required pairs. -/
def count (r : P → ℕ) := ∑ b, (univ.filter fun a => requiredPair r a b).card
/-- Every antichain has size at most w. -/
def bounded (P : Type) [PartialOrder P] (w : ℕ) :=
  ∀ C : Finset P, (∀ a ∈ C, ∀ b ∈ C, a ≤ b → a = b) → C.card ≤ w
/-- Sharp upper bound with w = k+1 and labels from zero through n-1. -/
theorem size_bound (h : StrictMono r) (inj : Function.Injective r)
    (len : ∀ a, r a < Fintype.card P) (k : ℕ) (w : bounded P (k+1)) :
    count r ≤ ∑ i ∈ range (Fintype.card P), min i k := by
  exact Neighbor.size_le h inj len w
/-- An attaining order and labelling for every size and width bound. -/
theorem attains (n k : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q) (_ : DecidableEq Q) (s : Q → ℕ),
      Fintype.card Q = n ∧ StrictMono s ∧ Function.Injective s ∧
      (∀ a, s a < n) ∧ bounded Q (k+1) ∧ count s = ∑ i ∈ range n, min i k := by
  exact Neighbor.attains n k

end
end Consecutive
