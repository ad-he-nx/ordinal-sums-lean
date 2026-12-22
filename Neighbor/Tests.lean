module

public import Neighbor.Moves

@[expose] public section

/-! A query set fixed before seeing the comparison probabilities.
The full-support laws below have the prescribed strict majority order.
The test can use any function of the reported probabilities. -/
namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}

variable {r : α → ℕ} {a b : α} {q : ℝ}

def inv (f : List α → ℝ) (i j : α) := ∑ l ∈ ahead j i, f l

structure Admissible (r : α → ℕ) (f : List α → ℝ) : Prop where
  positive : ∀ l ∈ Ext univ, 0 < f l
  total : ∑ l ∈ Ext univ, f l = 1
  majority : ∀ i j, r i < r j → inv f i j < 1/2

def Below (r : α → ℕ) (f : List α → ℝ) (q : ℝ) :=
  ∀ i j, r i < r j → inv f i j ≤ q

def Decides (r : α → ℕ) (q : ℝ) (ask : α → α → Prop) : Prop :=
  ∀ f g, Admissible r f → Admissible r g →
    (∀ i j, r i < r j → ask i j → inv f i j = inv g i j) →
      (Below r f q ↔ Below r g q)

theorem suffices_tests (hr : StrictMono r) (hq : 0 ≤ q)
    {f : List α → ℝ} (hf : Admissible r f) :
    Below r f q ↔ (∀ i j, Terminal r i j → inv f i j ≤ q) := by
  refine ⟨fun h i j t => h i j t.1,?_⟩
  intro h i j ij
  by_cases e : i ≤ j
  · have u : ahead j i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro l hl
      obtain ⟨m,s⟩ := mem_filter.mp hl
      exact s.not_ge (one_order e m)
    rwa [inv,u,sum_empty]
  obtain ⟨u,v,_,_,t,sub,_⟩ := shrink hr ij e
  apply le_trans _ (h u v t)
  exact sum_le_sum_of_subset_of_nonneg sub fun l hl _ => (hf.positive l (mem_filter.mp hl).1).le

/-- Add two equal atoms to a mixture of the reference extension
and the uniform law. -/
def mix (ref u v : List α) (e c : ℝ) (l : List α) :=
  e / (Ext (univ : Finset α)).card +
    (if l = ref then 1-e-2*c else 0) +
    (if l = u then c else 0) +
    (if l = v then c else 0)

theorem mixture {ref u v : List α} (hl : ref ∈ Ext univ) (hu : u ∈ Ext univ)
    (hv : v ∈ Ext univ) (ord : ∀ i j, r i < r j → ref ∉ ahead j i)
    {e c : ℝ} (ep : 0 < e) (cp : 0 < c) (lim : e+2*c < 1/2) :
    Admissible r (mix ref u v e c) ∧
    ∀ i j, r i < r j → ∃ z, 0 ≤ z ∧ z ≤ e ∧
      z = ((ahead j i).card:ℝ)*(e / (Ext (univ : Finset α)).card) ∧
      inv (mix ref u v e c) i j =
        z + (if u ∈ ahead j i then c else 0) + (if v ∈ ahead j i then c else 0) := by
  have pos : 0 < ((Ext (univ : Finset α)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (ext_nonempty _))
  have s (B : Finset (List α)) : ∑ l ∈ B, mix ref u v e c l =
      (B.card:ℝ)*(e / (Ext (univ : Finset α)).card) +
        (if ref ∈ B then 1-e-2*c else 0) +
        (if u ∈ B then c else 0) + (if v ∈ B then c else 0) := by
    simp only [mix,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
  have formula (i j : α) (h : r i < r j) :
      inv (mix ref u v e c) i j =
      ((ahead j i).card:ℝ)*(e / (Ext (univ : Finset α)).card) +
        (if u ∈ ahead j i then c else 0) + (if v ∈ ahead j i then c else 0) := by
    rw [inv,s,ite_eq_right (ord i j h),add_zero]
  have bd (i j : α) : ((ahead j i).card:ℝ)*(e / (Ext (univ : Finset α)).card) ≤ e := by
    have le : ((ahead j i).card:ℝ) ≤ (Ext (univ : Finset α)).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ e / (Ext (univ : Finset α)).card)).trans
    rw [mul_div_cancel₀ _ pos.ne']
  refine ⟨⟨?_,?_,?_⟩,fun i j h => ⟨_,by positivity,bd i j,rfl,formula i j h⟩⟩
  · intro l _
    have : 0 < e / (Ext (univ : Finset α)).card := by positivity
    unfold mix
    split_ifs <;> linarith
  · rw [s,mul_div_cancel₀ _ pos.ne',ite_eq_left hl,ite_eq_left hu,ite_eq_left hv]
    ring
  intro i j ij
  rw [formula i j ij]
  split_ifs <;> linarith only [cp,lim,bd i j]

/-- At every interior cutoff, even knowing *all* other comparison
probabilities cannot replace one omitted terminal comparison. -/
theorem indispensable (hr : StrictMono r) (one : Function.Injective r)
    (q0 : 0 < q) (q1 : q < 1/2) (t : Terminal r a b) :
    ∃ f g, Admissible r f ∧ Admissible r g ∧ Below r f q ∧ q < inv g a b ∧
      ∀ i j, r i < r j → ¬(i=a ∧ j=b) → inv f i j = inv g i j := by
  let e := min (q/4) ((1/2-q)/4)
  let c := (q+e)/2
  have ep : 0 < e := lt_min (by positivity) (by linarith)
  have e1 : e ≤ q/4 := min_le_left _ _
  have e2 : e ≤ (1/2-q)/4 := min_le_right _ _
  have cp : 0 < c := by unfold c;positivity
  have lim : e+2*c < 1/2 := by unfold c;linarith
  obtain ⟨l,hl,ord⟩ := reference hr
  obtain ⟨u,hu,Lu⟩ := move_left hr one t False
  obtain ⟨v,hv,Rv⟩ := move_right hr one t False
  obtain ⟨x,hx,Lx⟩ := move_left hr one t True
  obtain ⟨y,hy,Ry⟩ := move_right hr one t True
  obtain ⟨f,F⟩ := mixture hl hu hv ord ep cp lim
  obtain ⟨g,G⟩ := mixture hl hx hy ord ep cp lim
  refine ⟨_,_,f,g,?_,?_,?_⟩
  · intro i j ij
    obtain ⟨z,_,zb,_,formula⟩ := F i j ij
    have u1 : e+c ≤ q := by unfold c;linarith
    have d : ¬ (u ∈ ahead j i ∧ v ∈ ahead j i) := by
      rw [Lu i j ij,Rv i j ij]
      grind
    rw [formula]
    split_ifs <;> first | linarith | tauto
  · obtain ⟨z,zp,_,_,formula⟩ := G a b t.1
    have sx : x ∈ ahead b a := (Lx a b t.1).mpr (by simp)
    have sy : y ∈ ahead b a := (Ry a b t.1).mpr (by simp)
    rw [formula,ite_eq_left sx,ite_eq_left sy]
    unfold c
    linarith
  intro i j ij different
  obtain ⟨z,_,_,ze,hz⟩ := F i j ij
  obtain ⟨w,_,_,we,hw⟩ := G i j ij
  have lft : u ∈ ahead j i ↔ x ∈ ahead j i := by
    rw [Lu i j ij,Lx i j ij];grind
  have rgt : v ∈ ahead j i ↔ y ∈ ahead j i := by
    rw [Rv i j ij,Ry i j ij];grind
  simp only [hz,hw,ze,we,lft,rgt]

theorem exact_tests (hr : StrictMono r) (one : Function.Injective r)
    (q0 : 0 < q) (q1 : q < 1/2) (ask : α → α → Prop) :
    Decides r q ask ↔ ∀ i j, Terminal r i j → ask i j := by
  constructor
  · intro decide i j t
    by_contra no
    obtain ⟨f,g,hf,hg,ok,bad,same⟩ := indispensable hr one q0 q1 t
    have rest := decide f g hf hg fun a b ab tested =>
      same a b ab (by rintro ⟨rfl,rfl⟩;contradiction)
    exact bad.not_ge ((rest.mp ok) i j t.1)
  intro all f g hf hg e
  rw [suffices_tests hr q0.le hf,suffices_tests hr q0.le hg]
  exact ⟨fun a i j t => (e i j t.1 (all i j t)) ▸ a i j t,
    fun a i j t => (e i j t.1 (all i j t)).symm ▸ a i j t⟩

end
end Neighbor

