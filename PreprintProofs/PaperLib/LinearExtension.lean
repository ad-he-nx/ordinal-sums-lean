module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Perm

/-!
# Linear Extensions of Finite Posets and Extremal Decompositions

This module develops the order-theoretic and enumerative foundations of linear extensions of
finite preorders and partially ordered sets:
1. Unbundled linear extensions (`Equiv.IsLinearExtension`), characterizations via monotone and
   strictly monotone inverse bijections (`Equiv.isLinearExtension_iff_monotone_symm`,
   `Equiv.isLinearExtension_iff_lt`, `Equiv.isLinearExtension_iff_strictMono_symm`), decidability
   (`Equiv.instDecidableIsLinearExtension`), and nontrivial positive and negative witnesses
   (`Equiv.isLinearExtension_refl_fin_two`, `Equiv.not_isLinearExtension_swap_fin_two`,
   `Equiv.exists_not_isLinearExtension_of_nontrivial`).
2. The linear extension count $e(P)$ (`Order.linearExtensionCount`), trivial and chain cases
   (`Order.linearExtensionCount_of_subsingleton`, `Order.linearExtensionCount_of_isEmpty`,
   `Equiv.isLinearExtension_iff_eq_orderIsoFinOfCardEq`,
   `Order.linearExtensionCount_of_linearOrder`), functorial invariance under order isomorphisms
   (`OrderIso.linearExtensionEquiv`, `OrderIso.linearExtensionCount_eq`), order-dual symmetry
   (`Order.linearExtensionOrderDualEquiv`, `Order.linearExtensionCount_orderDual`), the factorial
   upper bound (`Order.linearExtensionCount_le_factorial`), and the discrete-order characterization
   of equality (`Order.linearExtensionCount_eq_factorial_iff`).
3. Boundary evaluations at $0$ and $n - 1$ (`Equiv.IsLinearExtension.isMin_apply_zero`,
   `Equiv.IsLinearExtension.isMax_apply_last`,
   `Equiv.IsLinearExtension.apply_zero_eq_of_forall_le`,
   `Equiv.IsLinearExtension.apply_last_eq_of_forall_ge`), the last-step fiber bijection
   (`Order.linearExtensionLastFiberEquiv`), recursive decompositions over maximal and minimal
   elements (`Order.linearExtensionCount_eq_sum_isMax`,
   `Order.linearExtensionCount_eq_sum_maximal`, `Order.linearExtensionCount_eq_sum_isMin`,
   `Order.linearExtensionCount_eq_sum_minimal`), and positivity / finite Szpilrajn existence
   (`Order.linearExtensionCount_pos`, `Equiv.exists_isLinearExtension`,
   `Equiv.exists_isLinearExtension_natCard`).

## Main declarations

- `Equiv.IsLinearExtension`, `Order.linearExtensionCount`: linear extension predicate for
  bijections $e : \alpha \simeq P$ and linear extension count $e(P)$ of a finite preorder $P$.
- `OrderIso.linearExtensionEquiv`, `OrderIso.linearExtensionCount_eq`,
  `Order.linearExtensionOrderDualEquiv`, `Order.linearExtensionCount_orderDual`: functorial
  order-isomorphism transport and order-dual symmetry.
- `Order.linearExtensionCount_le_factorial`, `Order.linearExtensionCount_eq_factorial_iff`:
  factorial upper bound $e(P) \le |P|!$ and discrete-order characterization of equality.
- `Order.linearExtensionLastFiberEquiv`, `Order.linearExtensionCount_eq_sum_isMax`,
  `Order.linearExtensionCount_eq_sum_maximal`, `Order.linearExtensionCount_eq_sum_isMin`,
  `Order.linearExtensionCount_eq_sum_minimal`: fiber bijection and recursive decompositions over
  maximal and minimal elements.
- `Order.linearExtensionCount_pos`, `Equiv.exists_isLinearExtension`,
  `Equiv.exists_isLinearExtension_natCard`: positivity $e(P) \ge 1$ and existence of linear
  extensions for finite posets.

## References

* József Balogh, Ramon I. Garcia, Michael C. Wigal, *On the number of $P$-free set systems for
  tree posets $P$*, arXiv:2405.09635 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section LinearExtension

/-- Given types $\alpha$ and $P$ equipped with binary relations $\le$, a bijection
$e : \alpha \simeq P$ is a linear extension of $P$ indexed by $\alpha$ if for all
$i, j \in \alpha$, $e(i) \le e(j)$ in $P$ implies $i \le j$ in $\alpha$. -/
def _root_.Equiv.IsLinearExtension {α P : Type*} [LE α] [LE P] (e : α ≃ P) : Prop :=
  ∀ ⦃i j : α⦄, e i ≤ e j → i ≤ j

/-- Characterization of `Equiv.IsLinearExtension` as reflecting the relation $\le$. -/
@[simp, grind =]
lemma _root_.Equiv.isLinearExtension_iff {α P : Type*} [LE α] [LE P] {e : α ≃ P} :
    e.IsLinearExtension ↔ ∀ ⦃i j : α⦄, e i ≤ e j → i ≤ j :=
  Iff.rfl

/-- A linear extension $e : \alpha \simeq P$ reflects $\le$: $e(i) \le e(j)$ implies $i \le j$. -/
lemma _root_.Equiv.IsLinearExtension.le_of_le {α P : Type*} [LE α] [LE P]
    {e : α ≃ P} (he : e.IsLinearExtension) {i j : α} (hij : e i ≤ e j) :
    i ≤ j :=
  he hij

/-- The inverse of a linear extension $e : \alpha \simeq P$ preserves $\le$: $x \le y$ implies
$e^{-1}(x) \le e^{-1}(y)$. -/
lemma _root_.Equiv.IsLinearExtension.symm_le_of_le {α P : Type*} [LE α] [LE P]
    {e : α ≃ P} (he : e.IsLinearExtension) {x y : P} (hxy : x ≤ y) :
    e.symm x ≤ e.symm y := by
  apply he.le_of_le
  simpa only [Equiv.apply_symm_apply] using hxy

/-- A bijection $e : \alpha \simeq P$ between preorders is a linear extension if and only if its
inverse bijection $e^{-1} : P \simeq \alpha$ is monotone. -/
@[grind =]
lemma _root_.Equiv.isLinearExtension_iff_monotone_symm {α P : Type*} [Preorder α] [Preorder P]
    {e : α ≃ P} :
    e.IsLinearExtension ↔ Monotone e.symm := by
  refine ⟨fun he _ _ hxy ↦ he.symm_le_of_le hxy, fun h i j hij ↦ ?_⟩
  simpa only [Equiv.symm_apply_apply] using h hij

/-- When $\alpha$ and $P$ are partial orders, a bijection $e : \alpha \simeq P$ is a linear
extension if and only if $e(i) < e(j)$ implies $i < j$ for all $i, j \in \alpha$. -/
@[grind =]
lemma _root_.Equiv.isLinearExtension_iff_lt {α P : Type*} [PartialOrder α] [PartialOrder P]
    {e : α ≃ P} :
    e.IsLinearExtension ↔ ∀ ⦃i j : α⦄, e i < e j → i < j := by
  refine ⟨fun h i j hij ↦ lt_of_le_of_ne (h hij.le) fun heq ↦ hij.ne (congr_arg e heq),
    fun h i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with heq | hlt
  · exact (e.injective heq).le
  · exact (h hlt).le

/-- When $\alpha$ and $P$ are partial orders, a linear extension $e : \alpha \simeq P$ reflects
strict inequality: $e(i) < e(j)$ implies $i < j$. -/
lemma _root_.Equiv.IsLinearExtension.lt_of_lt {α P : Type*} [PartialOrder α] [PartialOrder P]
    {e : α ≃ P} (he : e.IsLinearExtension) {i j : α} (hij : e i < e j) :
    i < j :=
  Equiv.isLinearExtension_iff_lt.mp he hij

/-- When $\alpha$ and $P$ are partial orders, the inverse of a linear extension
$e : \alpha \simeq P$ preserves strict inequality: $x < y$ implies $e^{-1}(x) < e^{-1}(y)$. -/
lemma _root_.Equiv.IsLinearExtension.symm_lt_of_lt {α P : Type*} [PartialOrder α] [PartialOrder P]
    {e : α ≃ P} (he : e.IsLinearExtension) {x y : P} (hxy : x < y) :
    e.symm x < e.symm y := by
  apply he.lt_of_lt
  simpa only [Equiv.apply_symm_apply] using hxy

/-- When $\alpha$ and $P$ are partial orders, a bijection $e : \alpha \simeq P$ is a linear
extension if and only if its inverse bijection $e^{-1} : P \simeq \alpha$ is strictly
monotone. -/
@[grind =]
lemma _root_.Equiv.isLinearExtension_iff_strictMono_symm {α P : Type*} [PartialOrder α]
    [PartialOrder P] {e : α ≃ P} :
    e.IsLinearExtension ↔ StrictMono e.symm := by
  refine ⟨fun he _ _ hxy ↦ he.symm_lt_of_lt hxy,
    fun h ↦ Equiv.isLinearExtension_iff_lt.mpr fun i j hij ↦ ?_⟩
  simpa only [Equiv.symm_apply_apply] using h hij

/-- Every bijection from a preorder into a subsingleton type equipped with $\le$ is a linear
extension. -/
lemma _root_.Equiv.isLinearExtension_of_subsingleton {α P : Type*} [Preorder α] [LE P]
    [Subsingleton P] (e : α ≃ P) :
    e.IsLinearExtension := by
  intro i j _
  have : Subsingleton α := e.subsingleton
  exact (Subsingleton.elim i j).le

/-- Every order isomorphism $f : \alpha \simeq_{\mathrm{o}} P$ has an underlying bijection that is
a linear extension. -/
lemma _root_.OrderIso.isLinearExtension {α P : Type*} [LE α] [LE P] (f : α ≃o P) :
    f.toEquiv.IsLinearExtension :=
  fun _ _ hij ↦ f.le_iff_le.mp hij

/-- `Equiv.IsLinearExtension` is decidable when $\alpha$ is a `Fintype` and both $\le$ relations
are decidable. -/
instance _root_.Equiv.instDecidableIsLinearExtension {α P : Type*} [Fintype α] [LE α] [LE P]
    [DecidableLE α] [DecidableLE P] (e : α ≃ P) : Decidable e.IsLinearExtension :=
  decidable_of_iff (∀ i j : α, e i ≤ e j → i ≤ j) e.isLinearExtension_iff.symm

/-- Positive witness on the nontrivial chain $\mathrm{Fin}\, 2$: `Equiv.refl (Fin 2)` is a linear
extension. -/
theorem _root_.Equiv.isLinearExtension_refl_fin_two :
    (Equiv.refl (Fin 2)).IsLinearExtension :=
  fun _ _ hij ↦ hij

/-- Negative witness on the nontrivial chain $\mathrm{Fin}\, 2$: swapping $0$ and $1$ is not a
linear extension. -/
theorem _root_.Equiv.not_isLinearExtension_swap_fin_two :
    ¬ (Equiv.swap (0 : Fin 2) 1).IsLinearExtension := by
  decide

/-- On every nontrivial linear order $\alpha$, swapping two distinct elements yields a bijection
$\alpha \simeq \alpha$ that fails to be a linear extension. -/
theorem _root_.Equiv.exists_not_isLinearExtension_of_nontrivial (α : Type*)
    [LinearOrder α] [Nontrivial α] :
    ∃ e : α ≃ α, ¬ e.IsLinearExtension := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨Equiv.swap a b, fun h ↦ hlt.not_ge ?_⟩
    have hle : Equiv.swap a b b ≤ Equiv.swap a b a := by simp [hlt.le]
    exact h hle
  · refine ⟨Equiv.swap b a, fun h ↦ hgt.not_ge ?_⟩
    have hle : Equiv.swap b a a ≤ Equiv.swap b a b := by simp [hgt.le]
    exact h hle

end LinearExtension

section LinearExtensionCount

open scoped Nat

/-- The number $e(P)$ of linear extensions of a finite preorder $P$, defined as the cardinality of
the subtype of bijections $e : \mathrm{Fin}\,|P| \simeq P$ satisfying `Equiv.IsLinearExtension`. -/
noncomputable def linearExtensionCount (P : Type*) [Preorder P] [Finite P] : ℕ :=
  let _ : Fintype P := Fintype.ofFinite P
  Nat.card {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}

/-- When $P$ carries a `Fintype` instance, `Order.linearExtensionCount` equals `Nat.card` of the
subtype of bijections $e : \mathrm{Fin}\,|P| \simeq P$ satisfying `Equiv.IsLinearExtension`. -/
lemma linearExtensionCount_eq_natCard (P : Type*) [Preorder P] [Fintype P] :
    linearExtensionCount P = Nat.card {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} := by
  dsimp only [linearExtensionCount]
  congr!

/-- `Order.linearExtensionCount` on a finite preorder $P$ equals `Nat.card` of the subtype of
linear extensions $e : \mathrm{Fin}\,(\mathrm{Nat.card}\, P) \simeq P$. -/
lemma linearExtensionCount_def (P : Type*) [Preorder P] [Finite P] :
    linearExtensionCount P = Nat.card {e : Fin (Nat.card P) ≃ P // e.IsLinearExtension} := by
  cases nonempty_fintype P
  rw [linearExtensionCount_eq_natCard]
  have hc : Nat.card P = Fintype.card P := Nat.card_eq_fintype_card
  exact Nat.card_congr
    { toFun := fun e ↦ ⟨(finCongr hc).trans e.val, fun _ _ h ↦ e.property h⟩
      invFun := fun e ↦ ⟨(finCongr hc).symm.trans e.val, fun _ _ h ↦ e.property h⟩
      left_inv := fun e ↦ by ext i; simp
      right_inv := fun e ↦ by ext i; simp }

/-- When $P$ and its subtype of linear extensions carry `Fintype` instances,
`Order.linearExtensionCount` agrees with `Fintype.card` of that subtype. -/
lemma linearExtensionCount_eq_card (P : Type*) [Preorder P] [Fintype P]
    [Fintype {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}] :
    linearExtensionCount P =
      Fintype.card {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} := by
  rw [linearExtensionCount_eq_natCard, Nat.card_eq_fintype_card]

/-- Every subsingleton (empty or one-element) preorder $P$ has $e(P) = 1$. -/
@[simp, grind =]
theorem linearExtensionCount_of_subsingleton (P : Type*) [Preorder P] [Subsingleton P] :
    linearExtensionCount P = 1 := by
  classical
  cases nonempty_fintype P
  rw [linearExtensionCount_eq_card]
  obtain ⟨e₀⟩ : Nonempty (Fin (Fintype.card P) ≃ P) := ⟨(Fintype.equivFin P).symm⟩
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨e₀, Equiv.isLinearExtension_of_subsingleton e₀⟩,
      fun e ↦ Subtype.ext (Subsingleton.elim e.val e₀)⟩

/-- Every empty preorder $P$ has $e(P) = 1$. -/
theorem linearExtensionCount_of_isEmpty (P : Type*) [Preorder P] [IsEmpty P] :
    linearExtensionCount P = 1 :=
  linearExtensionCount_of_subsingleton P

/-- In a finite linear order $P$, a bijection $e : \mathrm{Fin}\,|P| \simeq P$ is a linear
extension if and only if $e$ equals the underlying bijection of `Fintype.orderIsoFinOfCardEq`. -/
lemma _root_.Equiv.isLinearExtension_iff_eq_orderIsoFinOfCardEq {P : Type*} [LinearOrder P]
    [Fintype P] (e : Fin (Fintype.card P) ≃ P) :
    e.IsLinearExtension ↔ e = (Fintype.orderIsoFinOfCardEq P rfl).toEquiv := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · have hmono : Monotone e := by
      intro i j hij
      by_contra! hlt
      exact not_lt_of_ge hij (he.lt_of_lt hlt)
    let eIso : Fin (Fintype.card P) ≃o P :=
      e.toOrderIso hmono fun _ _ hij ↦ he.symm_le_of_le hij
    have huniq : eIso = Fintype.orderIsoFinOfCardEq P rfl :=
      Subsingleton.elim eIso (Fintype.orderIsoFinOfCardEq P rfl)
    exact congr_arg RelIso.toEquiv huniq
  · subst he
    exact (Fintype.orderIsoFinOfCardEq P rfl).isLinearExtension

/-- Every finite linear order $P$ admits a unique linear extension, so $e(P) = 1$. -/
@[simp, grind =]
theorem linearExtensionCount_of_linearOrder (P : Type*) [LinearOrder P] [Finite P] :
    linearExtensionCount P = 1 := by
  classical
  cases nonempty_fintype P
  rw [linearExtensionCount_eq_card]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨(Fintype.orderIsoFinOfCardEq P rfl).toEquiv,
    (Equiv.isLinearExtension_iff_eq_orderIsoFinOfCardEq _).mpr rfl⟩, fun e ↦ ?_⟩
  exact Subtype.ext ((Equiv.isLinearExtension_iff_eq_orderIsoFinOfCardEq e.val).mp e.property)

/-- An order isomorphism $f : P \simeq_{\mathrm{o}} Q$ between finite preorders induces a canonical
bijection between their subtypes of linear extensions. -/
def _root_.OrderIso.linearExtensionEquiv {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) :
    {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} ≃
      {e : Fin (Fintype.card Q) ≃ Q // e.IsLinearExtension} where
  toFun e :=
    ⟨(finCongr (Fintype.card_congr f.toEquiv).symm).trans (e.val.trans f.toEquiv),
      fun _ _ hij ↦ e.property (f.le_iff_le.mp hij)⟩
  invFun e :=
    ⟨(finCongr (Fintype.card_congr f.toEquiv)).trans (e.val.trans f.symm.toEquiv),
      fun _ _ hij ↦ e.property (f.symm.le_iff_le.mp hij)⟩
  left_inv e := by
    ext i
    simp
  right_inv e := by
    ext i
    simp

@[simp, grind =]
lemma _root_.OrderIso.coe_linearExtensionEquiv_apply {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q)
    (e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}) (i : Fin (Fintype.card Q)) :
    (f.linearExtensionEquiv e).val i =
      f (e.val (finCongr (Fintype.card_congr f.toEquiv).symm i)) :=
  rfl

@[simp, grind =]
lemma _root_.OrderIso.coe_linearExtensionEquiv_symm_apply {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q)
    (e : {e : Fin (Fintype.card Q) ≃ Q // e.IsLinearExtension}) (i : Fin (Fintype.card P)) :
    (f.linearExtensionEquiv.symm e).val i =
      f.symm (e.val (finCongr (Fintype.card_congr f.toEquiv) i)) :=
  rfl

/-- The identity order isomorphism induces the identity equivalence on linear extensions. -/
@[simp, grind =]
lemma _root_.OrderIso.linearExtensionEquiv_refl (P : Type*) [Preorder P] [Fintype P] :
    (OrderIso.refl P).linearExtensionEquiv = Equiv.refl _ := by
  ext e i
  simp

/-- Composition of order isomorphisms induces composition of `OrderIso.linearExtensionEquiv`. -/
lemma _root_.OrderIso.linearExtensionEquiv_trans {P Q R : Type*} [Preorder P] [Preorder Q]
    [Preorder R] [Fintype P] [Fintype Q] [Fintype R] (f : P ≃o Q) (g : Q ≃o R) :
    (f.trans g).linearExtensionEquiv = f.linearExtensionEquiv.trans g.linearExtensionEquiv := by
  ext e i
  simp

/-- Inverting an order isomorphism inverts `OrderIso.linearExtensionEquiv`. -/
@[simp, grind =]
lemma _root_.OrderIso.linearExtensionEquiv_symm {P Q : Type*} [Preorder P] [Preorder Q]
    [Fintype P] [Fintype Q] (f : P ≃o Q) :
    f.symm.linearExtensionEquiv = f.linearExtensionEquiv.symm := by
  ext e i
  simp

/-- Order-isomorphic finite preorders have equal numbers of linear extensions. -/
theorem _root_.OrderIso.linearExtensionCount_eq {P Q : Type*} [Preorder P] [Preorder Q]
    [Finite P] [Finite Q] (f : P ≃o Q) :
    linearExtensionCount P = linearExtensionCount Q := by
  cases nonempty_fintype P
  cases nonempty_fintype Q
  rw [linearExtensionCount_eq_natCard, linearExtensionCount_eq_natCard]
  exact Nat.card_congr f.linearExtensionEquiv

/-- Reversing the index set via `Fin.revPerm` establishes a canonical bijection between the linear
extensions of a finite preorder $P$ and those of its order dual $P^{\mathrm{op}}$. -/
def linearExtensionOrderDualEquiv (P : Type*) [Preorder P] [Fintype P] :
    {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} ≃
      {e : Fin (Fintype.card P) ≃ Pᵒᵈ // e.IsLinearExtension} where
  toFun e :=
    ⟨Fin.revPerm.trans (e.val.trans OrderDual.toDual), fun _ _ hij ↦
      Fin.rev_le_rev.mp (e.property (OrderDual.toDual_le_toDual.mp hij))⟩
  invFun e :=
    ⟨Fin.revPerm.trans (e.val.trans OrderDual.ofDual), fun _ _ hij ↦
      Fin.rev_le_rev.mp (e.property (OrderDual.ofDual_le_ofDual.mp hij))⟩
  left_inv e := by ext i; simp [Fin.revPerm_apply]
  right_inv e := by ext i; simp [Fin.revPerm_apply]

@[simp, grind =]
lemma coe_linearExtensionOrderDualEquiv_apply (P : Type*) [Preorder P] [Fintype P]
    (e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension}) (i : Fin (Fintype.card P)) :
    (linearExtensionOrderDualEquiv P e).val i = OrderDual.toDual (e.val i.rev) :=
  rfl

@[simp, grind =]
lemma coe_linearExtensionOrderDualEquiv_symm_apply (P : Type*) [Preorder P] [Fintype P]
    (e : {e : Fin (Fintype.card P) ≃ Pᵒᵈ // e.IsLinearExtension}) (i : Fin (Fintype.card P)) :
    ((linearExtensionOrderDualEquiv P).symm e).val i = OrderDual.ofDual (e.val i.rev) :=
  rfl

/-- The inverse of `Order.linearExtensionOrderDualEquiv` on $P$ coincides with
`Order.linearExtensionOrderDualEquiv` on $P^{\mathrm{op}}$ followed by transport along
`(OrderIso.dualDual P).symm`. -/
lemma linearExtensionOrderDualEquiv_symm (P : Type*) [Preorder P] [Fintype P] :
    (linearExtensionOrderDualEquiv P).symm =
      (linearExtensionOrderDualEquiv Pᵒᵈ).trans
        (OrderIso.dualDual P).symm.linearExtensionEquiv := by
  ext e i
  rfl

/-- A finite preorder and its order dual have the same number of linear extensions. -/
@[simp]
theorem linearExtensionCount_orderDual (P : Type*) [Preorder P] [Finite P] :
    linearExtensionCount Pᵒᵈ = linearExtensionCount P := by
  cases nonempty_fintype P
  rw [linearExtensionCount_eq_natCard, linearExtensionCount_eq_natCard]
  exact (Nat.card_congr (linearExtensionOrderDualEquiv P)).symm

/-- For every finite preorder $P$, the number of linear extensions satisfies $e(P) \le |P|!$. -/
theorem linearExtensionCount_le_factorial (P : Type*) [Preorder P] [Finite P] :
    linearExtensionCount P ≤ (Nat.card P)! := by
  cases nonempty_fintype P
  classical
  rw [linearExtensionCount_eq_card, Nat.card_eq_fintype_card]
  calc
    Fintype.card {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} ≤
        Fintype.card (Fin (Fintype.card P) ≃ P) := Fintype.card_subtype_le _
    _ = (Fintype.card (Fin (Fintype.card P)))! := Fintype.card_equiv (Fintype.equivFin P).symm
    _ = (Fintype.card P)! := by rw [Fintype.card_fin]

/-- For a finite preorder $P$, the number of linear extensions equals $|P|!$ if and only if the
preorder relation on $P$ is discrete ($x \le y \implies x = y$ for all $x, y \in P$). -/
theorem linearExtensionCount_eq_factorial_iff (P : Type*) [Preorder P] [Finite P] :
    linearExtensionCount P = (Nat.card P)! ↔ ∀ x y : P, x ≤ y → x = y := by
  cases nonempty_fintype P
  classical
  rw [linearExtensionCount_eq_card, Nat.card_eq_fintype_card]
  have hperm : Fintype.card (Fin (Fintype.card P) ≃ P) = (Fintype.card P)! := by
    simpa only [Fintype.card_fin] using Fintype.card_equiv (Fintype.equivFin P).symm
  refine ⟨fun heq x y hxy ↦ ?_, fun hdisc ↦ ?_⟩
  · have hall : ∀ e : Fin (Fintype.card P) ≃ P, e.IsLinearExtension := by
      intro e
      by_contra hne
      have hlt : Fintype.card {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} <
          Fintype.card (Fin (Fintype.card P) ≃ P) :=
        Fintype.card_subtype_lt hne
      omega
    let e₀ : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
    let i : Fin (Fintype.card P) := e₀.symm x
    let j : Fin (Fintype.card P) := e₀.symm y
    have hij : i ≤ j := (hall e₀).symm_le_of_le hxy
    have hji : j ≤ i := by
      apply hall ((Equiv.swap i j).trans e₀)
      simpa [i, j] using hxy
    have heq_idx : i = j := le_antisymm hij hji
    simpa [i, j] using congr_arg e₀ heq_idx
  · have hall : ∀ e : Fin (Fintype.card P) ≃ P, e.IsLinearExtension :=
      fun e _ _ hij ↦ (e.injective (hdisc _ _ hij)).le
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv hall)).trans hperm

end LinearExtensionCount

section ExtremalDecomposition

/-- If $r \in P$ satisfies $r \le x$ for all $x \in P$, then any linear extension
$e : \mathrm{Fin}\, n \simeq P$ with $0 < n$ maps $0$ to $r$. -/
theorem _root_.Equiv.IsLinearExtension.apply_zero_eq_of_forall_le {P : Type*} [LE P] {n : ℕ}
    {e : Fin n ≃ P} (he : e.IsLinearExtension) {r : P} (hr : ∀ x : P, r ≤ x) (h0 : 0 < n) :
    e ⟨0, h0⟩ = r := by
  have hle : e (e.symm r) ≤ e ⟨0, h0⟩ := by
    rw [Equiv.apply_symm_apply]
    exact hr (e ⟨0, h0⟩)
  have hidx_eq : e.symm r = ⟨0, h0⟩ := Fin.ext (Nat.le_zero.mp (Fin.le_def.mp (he hle)))
  exact e.eq_symm_apply.mp hidx_eq.symm

/-- In any type $P$ with $\le$ and bottom element $\bot$, any linear extension
$e : \mathrm{Fin}\, n \simeq P$ with $0 < n$ maps $0$ to $\bot$. -/
theorem _root_.Equiv.IsLinearExtension.apply_zero_eq_bot {P : Type*} [LE P] [OrderBot P] {n : ℕ}
    {e : Fin n ≃ P} (he : e.IsLinearExtension) (h0 : 0 < n) :
    e ⟨0, h0⟩ = ⊥ :=
  he.apply_zero_eq_of_forall_le (fun _ ↦ bot_le) h0

/-- If $t \in P$ satisfies $x \le t$ for all $x \in P$, then any linear extension
$e : \mathrm{Fin}\, n \simeq P$ with $0 < n$ maps $n - 1$ to $t$. -/
theorem _root_.Equiv.IsLinearExtension.apply_last_eq_of_forall_ge {P : Type*} [LE P] {n : ℕ}
    {e : Fin n ≃ P} (he : e.IsLinearExtension) {t : P} (ht : ∀ x : P, x ≤ t) (h0 : 0 < n) :
    e ⟨n - 1, Nat.sub_lt h0 zero_lt_one⟩ = t := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt h0 zero_lt_one⟩
  have hle : e lastIdx ≤ e (e.symm t) := by
    rw [Equiv.apply_symm_apply]
    exact ht (e lastIdx)
  have hle_last : (e.symm t : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt (e.symm t).isLt
  have hidx_eq : e.symm t = lastIdx := Fin.ext (le_antisymm hle_last (Fin.le_def.mp (he hle)))
  exact e.eq_symm_apply.mp hidx_eq.symm

/-- In any type $P$ with $\le$ and top element $\top$, any linear extension
$e : \mathrm{Fin}\, n \simeq P$ with $0 < n$ maps $n - 1$ to $\top$. -/
theorem _root_.Equiv.IsLinearExtension.apply_last_eq_top {P : Type*} [LE P] [OrderTop P] {n : ℕ}
    {e : Fin n ≃ P} (he : e.IsLinearExtension) (h0 : 0 < n) :
    e ⟨n - 1, Nat.sub_lt h0 zero_lt_one⟩ = ⊤ :=
  he.apply_last_eq_of_forall_ge (fun _ ↦ le_top) h0

/-- For any preorder $P$, every linear extension $e : \mathrm{Fin}\, n \simeq P$ with $0 < n$ sends
the last index $n - 1$ to a maximal element of $P$. -/
theorem _root_.Equiv.IsLinearExtension.isMax_apply_last {P : Type*} [Preorder P] {n : ℕ}
    {e : Fin n ≃ P} (he : e.IsLinearExtension) (h0 : 0 < n) :
    IsMax (e ⟨n - 1, Nat.sub_lt h0 zero_lt_one⟩) := by
  intro x hx
  have hx' : e ⟨n - 1, Nat.sub_lt h0 zero_lt_one⟩ ≤ e (e.symm x) := by
    simpa only [Equiv.apply_symm_apply] using hx
  have hle_last : (e.symm x : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt (e.symm x).isLt
  have heq : e.symm x = ⟨n - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
    Fin.ext (le_antisymm hle_last (Fin.le_def.mp (he hx')))
  have hx_eq : x = e ⟨n - 1, Nat.sub_lt h0 zero_lt_one⟩ := by
    simpa only [Equiv.apply_symm_apply] using congr_arg e heq
  exact hx_eq.le

/-- For any preorder $P$, every linear extension $e : \mathrm{Fin}\, n \simeq P$ with $0 < n$ sends
the initial index $0$ to a minimal element of $P$. -/
theorem _root_.Equiv.IsLinearExtension.isMin_apply_zero {P : Type*} [Preorder P] {n : ℕ}
    {e : Fin n ≃ P} (he : e.IsLinearExtension) (h0 : 0 < n) :
    IsMin (e ⟨0, h0⟩) := by
  intro x hx
  have hx' : e (e.symm x) ≤ e ⟨0, h0⟩ := by simpa only [Equiv.apply_symm_apply] using hx
  have heq : e.symm x = ⟨0, h0⟩ := Fin.ext (Nat.le_zero.mp (Fin.le_def.mp (he hx')))
  have hx_eq : x = e ⟨0, h0⟩ := by simpa only [Equiv.apply_symm_apply] using congr_arg e heq
  exact hx_eq.ge

/-- Removing a single element $u$ from a finite type $P$ reduces `Nat.card` by $1$. -/
@[simp]
lemma natCard_subtype_ne {P : Type*} [Finite P] (u : P) :
    Nat.card {x : P // x ≠ u} = Nat.card P - 1 := by
  cases nonempty_fintype P
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (· = u), Fintype.card_subtype_eq]

private lemma card_subtype_ne {P : Type*} [Fintype P] (u : P) [Fintype {x : P // x ≠ u}] :
    Fintype.card {x : P // x ≠ u} = Fintype.card P - 1 := by
  classical
  have : Fintype {x : P // x = u} := Subtype.fintype (· = u)
  rw [Fintype.card_subtype_compl (· = u), Fintype.card_subtype_eq]

/-- For a maximal element $u$ of a nonempty finite poset $P$, restricting to the first $|P| - 1$
indices establishes a canonical bijection between the linear extensions of $P$ ending at $u$ and
the linear extensions of the induced subposet $\{x : P \mid x \ne u\}$. -/
noncomputable def linearExtensionLastFiberEquiv {P : Type*} [PartialOrder P] [Fintype P]
    (h0 : 0 < Fintype.card P) {u : P} (hu : IsMax u) [Fintype {x : P // x ≠ u}] :
    {e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} //
        e.val ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ = u} ≃
      {e' : Fin (Fintype.card {x : P // x ≠ u}) ≃ {x : P // x ≠ u} //
        e'.IsLinearExtension} where
  toFun e :=
    ⟨{
      toFun := fun i ↦
        have hi : (i : ℕ) < Fintype.card P - 1 := by
          simpa only [card_subtype_ne] using i.isLt
        ⟨e.val.val ⟨i, Nat.lt_of_lt_pred hi⟩, fun heq ↦ by
          have hinj := e.val.val.injective (heq.trans e.property.symm)
          exact hi.ne (congr_arg Fin.val hinj)⟩
      invFun := fun x ↦
        ⟨e.val.val.symm x.val, by
          rw [card_subtype_ne]
          have hle : (e.val.val.symm x.val : ℕ) ≤ Fintype.card P - 1 :=
            Nat.le_sub_one_of_lt (e.val.val.symm x.val).isLt
          refine lt_of_le_of_ne hle fun heq ↦ x.property ?_
          have hfin : e.val.val.symm x.val = ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
            Fin.ext heq
          simpa only [Equiv.apply_symm_apply, e.property] using congr_arg e.val.val hfin⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun x ↦ by ext; simp }, fun i j hij ↦ by
      have hij' : e.val.val ⟨i, Nat.lt_of_lt_pred (by simpa only [card_subtype_ne] using i.isLt)⟩ ≤
          e.val.val ⟨j, Nat.lt_of_lt_pred (by simpa only [card_subtype_ne] using j.isLt)⟩ := hij
      exact Fin.le_def.mpr (Fin.le_def.mp (e.val.property hij'))⟩
  invFun e' :=
    let _ : DecidableEq P := Classical.decEq P
    have hcard : Fintype.card P = Fintype.card {x : P // x ≠ u} + 1 := by
      rw [card_subtype_ne]; omega
    let extEquiv : Fin (Fintype.card P) ≃ P :=
      (finCongr hcard).trans
        (finSuccEquivLast.trans ((Equiv.optionCongr e'.val).trans (Equiv.optionSubtypeNe u)))
    have hlast : extEquiv ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ = u := by
      have hc : finCongr hcard ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ =
          Fin.last (Fintype.card {x : P // x ≠ u}) := by ext; simp
      simp [extEquiv, hc]
    have hlt_apply : ∀ (i : Fin (Fintype.card P))
        (hi : (i : ℕ) < Fintype.card {x : P // x ≠ u}), extEquiv i = (e'.val ⟨i, hi⟩).val := by
      intro i hi
      have hc : finCongr hcard i = (⟨i, hi⟩ : Fin (Fintype.card {x : P // x ≠ u})).castSucc := by
        ext; rfl
      dsimp only [extEquiv]
      rw [Equiv.trans_apply, hc, Equiv.trans_apply, finSuccEquivLast_castSucc]
      simp
    ⟨⟨extEquiv, fun i j hij ↦ by
      by_cases hj : (j : ℕ) = Fintype.card P - 1
      · exact Fin.le_def.mpr (hj ▸ Nat.le_sub_one_of_lt i.isLt)
      · have hj_lt : (j : ℕ) < Fintype.card {x : P // x ≠ u} := by
          rw [card_subtype_ne]
          exact lt_of_le_of_ne (Nat.le_sub_one_of_lt j.isLt) hj
        by_cases hi : (i : ℕ) = Fintype.card P - 1
        · have hi_eq : i = ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ := Fin.ext hi
          rw [hi_eq, hlast, hlt_apply j hj_lt] at hij
          exact ((e'.val ⟨j, hj_lt⟩).property (le_antisymm hij (hu hij)).symm).elim
        · have hi_lt : (i : ℕ) < Fintype.card {x : P // x ≠ u} := by
            rw [card_subtype_ne]
            exact lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) hi
          rw [hlt_apply i hi_lt, hlt_apply j hj_lt] at hij
          exact Fin.le_def.mpr (Fin.le_def.mp (e'.property hij))⟩, hlast⟩
  left_inv e := by
    let _ : DecidableEq P := Classical.decEq P
    have hcard : Fintype.card P = Fintype.card {x : P // x ≠ u} + 1 := by
      rw [card_subtype_ne]; omega
    ext i
    dsimp only [Equiv.coe_fn_symm_mk]
    by_cases hi : (i : ℕ) = Fintype.card P - 1
    · have hi_eq : i = ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ := Fin.ext hi
      have hc : finCongr hcard ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ =
          Fin.last (Fintype.card {x : P // x ≠ u}) := by ext; simp
      simp [hi_eq, hc, e.property]
    · have hi_lt : (i : ℕ) < Fintype.card {x : P // x ≠ u} := by
        rw [card_subtype_ne]; exact lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) hi
      have hc : finCongr hcard i = (⟨i, hi_lt⟩ : Fin (Fintype.card {x : P // x ≠ u})).castSucc := by
        ext; rfl
      rw [Equiv.trans_apply, hc, Equiv.trans_apply, finSuccEquivLast_castSucc]
      simp
  right_inv e' := by
    let _ : DecidableEq P := Classical.decEq P
    have hcard : Fintype.card P = Fintype.card {x : P // x ≠ u} + 1 := by
      rw [card_subtype_ne]; omega
    ext i
    dsimp only [Equiv.coe_fn_mk]
    have hi_lt : (i : ℕ) < Fintype.card P - 1 := by simpa only [card_subtype_ne] using i.isLt
    have hc : finCongr hcard ⟨i, Nat.lt_of_lt_pred hi_lt⟩ = i.castSucc := by ext; rfl
    simp [hc]

@[simp, grind =]
lemma coe_linearExtensionLastFiberEquiv_apply {P : Type*} [PartialOrder P] [Fintype P]
    (h0 : 0 < Fintype.card P) {u : P} (hu : IsMax u) [Fintype {x : P // x ≠ u}]
    (e : {e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} //
      e.val ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ = u})
    (i : Fin (Fintype.card {x : P // x ≠ u})) :
    ((linearExtensionLastFiberEquiv h0 hu e).val i).val =
      e.val.val ⟨i, Nat.lt_of_lt_pred (by simpa only [card_subtype_ne] using i.isLt)⟩ :=
  rfl

@[simp, grind =]
lemma coe_linearExtensionLastFiberEquiv_symm_apply_last {P : Type*} [PartialOrder P] [Fintype P]
    (h0 : 0 < Fintype.card P) {u : P} (hu : IsMax u) [Fintype {x : P // x ≠ u}]
    (e' : {e' : Fin (Fintype.card {x : P // x ≠ u}) ≃ {x : P // x ≠ u} // e'.IsLinearExtension}) :
    ((linearExtensionLastFiberEquiv h0 hu).symm e').val.val
      ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩ = u :=
  ((linearExtensionLastFiberEquiv h0 hu).symm e').property

@[simp, grind =]
lemma coe_linearExtensionLastFiberEquiv_symm_apply_lt {P : Type*} [PartialOrder P] [Fintype P]
    (h0 : 0 < Fintype.card P) {u : P} (hu : IsMax u) [Fintype {x : P // x ≠ u}]
    (e' : {e' : Fin (Fintype.card {x : P // x ≠ u}) ≃ {x : P // x ≠ u} // e'.IsLinearExtension})
    (i : Fin (Fintype.card P)) (hi : (i : ℕ) < Fintype.card {x : P // x ≠ u}) :
    ((linearExtensionLastFiberEquiv h0 hu).symm e').val.val i = (e'.val ⟨i, hi⟩).val := by
  let _ : DecidableEq P := Classical.decEq P
  have hcard : Fintype.card P = Fintype.card {x : P // x ≠ u} + 1 := by
    rw [card_subtype_ne]; omega
  have hc : finCongr hcard i = (⟨i, hi⟩ : Fin (Fintype.card {x : P // x ≠ u})).castSucc := by
    ext; rfl
  dsimp only [linearExtensionLastFiberEquiv, Equiv.coe_fn_symm_mk]
  rw [Equiv.trans_apply, hc, Equiv.trans_apply, finSuccEquivLast_castSucc]
  simp

/-- For any nonempty finite poset $P$, partitioning linear extensions by their terminal element
$e(|P| - 1)$ yields $e(P) = \sum_{u : \mathrm{IsMax}\, u} e(\{x : P \mid x \ne u\})$. -/
theorem linearExtensionCount_eq_sum_isMax (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    linearExtensionCount P =
      ∑ u ∈ {u : P | IsMax u}.toFinite.toFinset, linearExtensionCount {x : P // x ≠ u} := by
  cases nonempty_fintype P
  classical
  have h0 : 0 < Fintype.card P := Fintype.card_pos
  let lastIdx : Fin (Fintype.card P) := ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩
  rw [linearExtensionCount_eq_card P, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun e : {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} ↦ e.val lastIdx)
    (t := {u : P | IsMax u}.toFinite.toFinset)
    (fun e _ ↦ (Set.Finite.mem_toFinset _).mpr (e.property.isMax_apply_last h0))]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← Fintype.card_coe, linearExtensionCount_eq_card {x : P // x ≠ u}]
  refine Fintype.card_congr ?_
  exact (Equiv.subtypeEquivRight fun e ↦ by simp [lastIdx]).trans
    (linearExtensionLastFiberEquiv h0 ((Set.Finite.mem_toFinset _).mp hu))

/-- Maximal-element recurrence for `Order.linearExtensionCount` stated via `Maximal` on
`Set.univ`. -/
theorem linearExtensionCount_eq_sum_maximal (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    linearExtensionCount P =
      ∑ u ∈ {u : P | Maximal (· ∈ Set.univ) u}.toFinite.toFinset,
        linearExtensionCount {x : P // x ≠ u} := by
  rw [linearExtensionCount_eq_sum_isMax P]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

/-- Canonical order isomorphism identifying
$\{x : P^{\mathrm{op}} \mid x \ne \mathrm{toDual}\, r\}$ with
$(\{x : P \mid x \ne r\})^{\mathrm{op}}$. -/
def _root_.OrderIso.subtypeNeOrderDualOrderIso {P : Type*} [Preorder P] (r : P) :
    {x : Pᵒᵈ // x ≠ OrderDual.toDual r} ≃o ({x : P // x ≠ r})ᵒᵈ where
  toFun x := OrderDual.toDual ⟨OrderDual.ofDual x.val,
    fun h ↦ x.property (congr_arg OrderDual.toDual h)⟩
  invFun x :=
    ⟨OrderDual.toDual (OrderDual.ofDual x).val,
      fun h ↦ (OrderDual.ofDual x).property (congr_arg OrderDual.ofDual h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma _root_.OrderIso.subtypeNeOrderDualOrderIso_apply {P : Type*} [Preorder P] (r : P)
    (x : {x : Pᵒᵈ // x ≠ OrderDual.toDual r}) :
    (OrderDual.ofDual (OrderIso.subtypeNeOrderDualOrderIso r x)).val = OrderDual.ofDual x.val :=
  rfl

@[simp, grind =]
lemma _root_.OrderIso.subtypeNeOrderDualOrderIso_symm_apply {P : Type*} [Preorder P] (r : P)
    (x : ({x : P // x ≠ r})ᵒᵈ) :
    ((OrderIso.subtypeNeOrderDualOrderIso r).symm x).val =
      OrderDual.toDual (OrderDual.ofDual x).val :=
  rfl

/-- For any nonempty finite poset $P$, partitioning linear extensions by their initial element
$e(0)$ yields $e(P) = \sum_{r : \mathrm{IsMin}\, r} e(\{x : P \mid x \ne r\})$. -/
theorem linearExtensionCount_eq_sum_isMin (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    linearExtensionCount P =
      ∑ r ∈ {r : P | IsMin r}.toFinite.toFinset, linearExtensionCount {x : P // x ≠ r} := by
  have : Nonempty Pᵒᵈ := ‹Nonempty P›
  rw [← linearExtensionCount_orderDual P, linearExtensionCount_eq_sum_isMax Pᵒᵈ]
  refine Finset.sum_bij (fun x _ ↦ OrderDual.ofDual x) ?_ ?_ ?_ ?_
  · intro x hx
    exact (Set.Finite.mem_toFinset _).mpr
      (isMax_toDual_iff.mp ((Set.Finite.mem_toFinset _).mp hx))
  · intro x₁ _ x₂ _ h
    exact OrderDual.ofDual.injective h
  · intro r hr
    exact ⟨OrderDual.toDual r,
      (Set.Finite.mem_toFinset _).mpr (isMax_toDual_iff.mpr ((Set.Finite.mem_toFinset _).mp hr)),
      rfl⟩
  · intro x _
    obtain ⟨r, rfl⟩ := OrderDual.toDual.surjective x
    rw [(OrderIso.subtypeNeOrderDualOrderIso r).linearExtensionCount_eq,
      linearExtensionCount_orderDual]
    rfl

/-- Minimal-element recurrence for `Order.linearExtensionCount` stated via `Minimal` on
`Set.univ`. -/
theorem linearExtensionCount_eq_sum_minimal (P : Type*) [PartialOrder P] [Finite P] [Nonempty P] :
    linearExtensionCount P =
      ∑ r ∈ {r : P | Minimal (· ∈ Set.univ) r}.toFinite.toFinset,
        linearExtensionCount {x : P // x ≠ r} := by
  rw [linearExtensionCount_eq_sum_isMin P]
  refine Finset.sum_congr (by ext r; simp) fun _ _ ↦ rfl

/-- Every finite poset $P$ admits at least one linear extension ($0 < e(P)$). -/
theorem linearExtensionCount_pos (P : Type*) [PartialOrder P] [Finite P] :
    0 < linearExtensionCount P := by
  revert P
  intro P _ _
  generalize hn : Nat.card P = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hP : Nonempty P
    · obtain ⟨u, _, hu⟩ := (Set.univ : Set P).toFinite.exists_maximal Set.univ_nonempty
      have hu_max : u ∈ {v : P | IsMax v}.toFinite.toFinset :=
        (Set.Finite.mem_toFinset _).mpr fun x hux ↦ hu (Set.mem_univ x) hux
      rw [linearExtensionCount_eq_sum_isMax P]
      have hpos : 0 < linearExtensionCount {x : P // x ≠ u} :=
        ih (Nat.card {x : P // x ≠ u})
          (by rw [natCard_subtype_ne, ← hn]; exact Nat.sub_lt Nat.card_pos zero_lt_one)
          {x : P // x ≠ u} rfl
      classical
      rw [← Finset.add_sum_erase _ _ hu_max]
      omega
    · have : IsEmpty P := not_nonempty_iff.mp hP
      rw [linearExtensionCount_of_isEmpty P]
      exact zero_lt_one

/-- For every finite poset $P$, the linear extension count $e(P)$ is nonzero. -/
theorem linearExtensionCount_ne_zero (P : Type*) [PartialOrder P] [Finite P] :
    linearExtensionCount P ≠ 0 :=
  (linearExtensionCount_pos P).ne'

/-- Every finite poset $P$ carrying a `Fintype` instance admits at least one linear extension
$e : \mathrm{Fin}\,|P| \simeq P$. -/
theorem _root_.Equiv.exists_isLinearExtension (P : Type*) [PartialOrder P] [Fintype P] :
    ∃ e : Fin (Fintype.card P) ≃ P, e.IsLinearExtension := by
  classical
  have hpos := linearExtensionCount_pos P
  rw [linearExtensionCount_eq_card] at hpos
  obtain ⟨⟨e, he⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨e, he⟩

/-- Every finite poset $P$ admits at least one linear extension
$e : \mathrm{Fin}\,(\mathrm{Nat.card}\, P) \simeq P$. -/
theorem _root_.Equiv.exists_isLinearExtension_natCard (P : Type*) [PartialOrder P] [Finite P] :
    ∃ e : Fin (Nat.card P) ≃ P, e.IsLinearExtension := by
  cases nonempty_fintype P
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
  exact ⟨(finCongr Nat.card_eq_fintype_card).trans e, fun _ _ hij ↦ he hij⟩

/-- Concrete evaluation on the diamond poset $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$: its two
incomparable middle elements $(0, 1)$ and $(1, 0)$ can appear in either order between $(0, 0)$
and $(1, 1)$, yielding $e(\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2) = 2$. -/
theorem linearExtensionCount_fin_two_prod :
    linearExtensionCount (Fin 2 × Fin 2) = 2 := by
  rw [linearExtensionCount_eq_card]
  decide

end ExtremalDecomposition

end Order
