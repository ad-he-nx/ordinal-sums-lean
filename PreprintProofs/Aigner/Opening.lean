module

public import PreprintProofs.Aigner.Extensions
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The three initial events in §3. Labels one, two, three are denoted
by x, y, z. The hypotheses here are local facts after the reduction
in §2.1. No probabilistic independence assumption is needed. -/
namespace Aigner
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

structure Opening (x y z : P) : Prop where
  xy : x ≠ y
  xz : x < z
  yz : y ≠ z
  min₁ : ∀ u, ¬ u < x
  min₂ : ∀ u, ¬ u < y
  /-- No other minimum or other point of mask 1. -/
  other : ∀ v, v ≠ x → v ≠ y → v ≠ z → ∃ w, w ≠ x ∧ w < v

noncomputable def before (x y : P) := (extensions P).filter (fun f => f x < f y)

noncomputable def middle (x y z : P) :=
  (extensions P).filter (fun f => f x < f y ∧ f y < f z)

theorem mem_before {f : Ranks P} :
    f ∈ before x y ↔ StrictMono f ∧ f x < f y := by
  simp only [before,Finset.mem_filter,mem_extensions]

theorem mem_middle {f : Ranks P} :
    f ∈ middle x y z ↔ StrictMono f ∧ f x < f y ∧ f y < f z := by
  simp only [middle,Finset.mem_filter,mem_extensions]

/-- The earliest element other than x must be y or z. -/
theorem Opening.earliest (o : Opening x y z) {f : Ranks P} (hf : StrictMono f) :
    (∀ v, v ≠ x → f y ≤ f v) ∨ (∀ v, v ≠ x → f z ≤ f v) := by
  have ne : (Finset.univ.erase x).Nonempty :=
    ⟨y,Finset.mem_erase.mpr ⟨o.xy.symm,Finset.mem_univ _⟩⟩
  obtain ⟨u,hu,low⟩ := Finset.exists_min_image _ f ne
  have l (v : P) (h : v ≠ x) := low v (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  by_cases a : u = y
  · exact Or.inl (a ▸ l)
  by_cases b : u = z
  · exact Or.inr (b ▸ l)
  obtain ⟨w,hw,lt⟩ := o.other u (Finset.mem_erase.mp hu).1 a b
  exact ((hf lt).not_ge (l w hw)).elim

theorem Opening.middle_first (o : Opening x y z) {f : Ranks P} (h : f ∈ middle x y z)
    (v : P) (vx : v ≠ x) (vy : v ≠ y) : f y < f v := by
  obtain ⟨hf,_,hyz⟩ := mem_middle.mp h
  rcases o.earliest hf with a | b
  · exact lt_of_le_of_ne (a v vx) (f.injective.ne vy.symm)
  · exact hyz.trans_le (b v vx)

noncomputable def exchange (x y : P) (f : Ranks P) : Ranks P :=
  (Equiv.swap x y).trans f

omit [PartialOrder P] in
lemma exchange_twice (x y : P) (f : Ranks P) : exchange x y (exchange x y f) = f := by
  ext u
  simp [exchange]

omit [PartialOrder P] in
lemma exchange_injective (x y : P) : Function.Injective (exchange x y) :=
  Function.LeftInverse.injective (exchange_twice x y)

/-- Swapping the initial 12 produces an extension in 21. -/
theorem Opening.subset (o : Opening x y z) :
    (middle x y z).image (exchange x y) ⊆ before y x := by
  intro f h
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨mono,xy,_⟩ := mem_middle.mp hg
  rw [mem_before]
  refine ⟨?_,by simpa [exchange] using xy⟩
  intro u v lt
  have vx : v ≠ x := fun e => o.min₁ u (e ▸ lt)
  have vy : v ≠ y := fun e => o.min₂ u (e ▸ lt)
  have last := o.middle_first hg v vx vy
  simp only [exchange,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne vx vy]
  by_cases ux : u = x
  · simpa only [ux,Equiv.swap_apply_left] using last
  by_cases uy : u = y
  · simpa only [uy,Equiv.swap_apply_right] using xy.trans last
  rw [Equiv.swap_apply_of_ne_of_ne ux uy]
  exact mono lt

theorem start_partition (xy : x ≠ y) (xz : x < z) (yz : y ≠ z) :
    (before y x).card + (middle x y z).card + (before z y).card = (extensions P).card := by
  have first : Disjoint (before y x) (middle x y z) := by
    refine Finset.disjoint_left.mpr ?_
    intro f a b
    exact (mem_before.mp a).2.asymm (mem_middle.mp b).2.1
  have second : Disjoint (before y x ∪ middle x y z) (before z y) := by
    refine Finset.disjoint_left.mpr ?_
    intro f a b
    obtain ⟨hf,zy⟩ := mem_before.mp b
    rcases Finset.mem_union.mp a with a | a
    · exact zy.asymm ((mem_before.mp a).2.trans (hf xz))
    · exact zy.asymm (mem_middle.mp a).2.2
  rw [← Finset.card_union_of_disjoint first,← Finset.card_union_of_disjoint second]
  congr 1
  ext f
  simp only [Finset.mem_union,mem_before,mem_middle,mem_extensions]
  constructor
  · rintro ((⟨hf,_⟩ | ⟨hf,_⟩) | ⟨hf,_⟩) <;> exact hf
  · intro hf
    rcases lt_or_gt_of_ne (f.injective.ne xy) with xy | yx
    · rcases lt_or_gt_of_ne (f.injective.ne yz) with yz | zy
      · exact .inl (.inr ⟨hf,xy,yz⟩)
      · exact .inr ⟨hf,zy⟩
    · exact .inl (.inl ⟨hf,yx⟩)

theorem at_most_third (h : prob P x y ≤ 1/3) :
    3*(before x y).card ≤ (extensions P).card := by
  have hp : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  change ((before x y).card:ℚ)/(extensions P).card ≤ 1/3 at h
  have hq : (3:ℚ)*(before x y).card ≤ (extensions P).card := by
    linarith only [(div_le_iff₀ hp).mp h]
  exact_mod_cast hq

theorem third_prob {s : Finset (Ranks P)} (h : 3*s.card = (extensions P).card) :
    (s.card:ℚ)/(extensions P).card = 1/3 := by
  have hp : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  have hq : (3:ℚ)*s.card = (extensions P).card := by exact_mod_cast h
  apply (div_eq_iff hp.ne').mpr
  linarith only [hq]

structure EqualStarts (x y z : P) : Prop where
  two : prob P y x = 1/3
  oneTwo : ((middle x y z).card:ℚ)/(extensions P).card = 1/3
  oneThree : prob P z y = 1/3
  saturated : (middle x y z).image (exchange x y) = before y x

theorem Opening.equal_starts (o : Opening x y z) (a : prob P y x ≤ 1/3)
    (b : prob P z y ≤ 1/3) : EqualStarts x y z := by
  have aa := at_most_third a
  have bb := at_most_third b
  have sum := start_partition o.xy o.xz o.yz
  have mid := Finset.card_le_card o.subset
  rw [Finset.card_image_of_injective _ (exchange_injective x y)] at mid
  refine ⟨third_prob (s:=before y x) (by omega),third_prob (by omega),
    third_prob (s:=before z y) (by omega),Finset.eq_of_subset_of_card_le o.subset ?_⟩
  rw [Finset.card_image_of_injective _ (exchange_injective x y)]
  omega

/-- Every extension starting with 2 starts with 21. -/
theorem Opening.after_two (o : Opening x y z) (eq : EqualStarts x y z)
    {f : Ranks P} (hf : f ∈ before y x) (v : P) (vx : v ≠ x) (vy : v ≠ y) :
    f x < f v := by
  rw [← eq.saturated] at hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  simpa only [exchange,Equiv.trans_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne vx vy] using o.middle_first hg v vx vy

/-- No mask 2 is possible. In fact every point other than the two minima
lies above x and, except for z, is above y or z. -/
theorem Opening.successors (o : Opening x y z) (eq : EqualStarts x y z)
    (v : P) (vx : v ≠ x) (vy : v ≠ y) :
    x < v ∧ (v ≠ z → y < v ∨ z < v) := by
  have allv (w : P) (wx : w ≠ x) (wy : w ≠ y) : x < w := by
    apply lt_of_le_of_ne _ wx.symm
    rw [order_iff_all_extensions]
    intro f hf
    have mono := mem_extensions.mp hf
    rcases lt_or_gt_of_ne (f.injective.ne o.xy) with xy | yx
    · rcases o.earliest mono with yy | zz
      · exact xy.le.trans (yy w wx)
      · exact (mono o.xz).le.trans (zz w wx)
    exact (o.after_two eq (mem_before.mpr ⟨mono,yx⟩) w wx wy).le
  refine ⟨allv v vx vy,?_⟩
  intro vz
  by_contra! h
  obtain ⟨w,hw,lt⟩ := o.other v vx vy vz
  have desc : ∀ u : P, u ≠ x → u ≤ v → ∃ t, t ≠ x ∧ t < u := by
    intro u ux uv
    by_cases e : u = v
    · subst u; exact ⟨w,hw,lt⟩
    have uv' := lt_of_le_of_ne uv e
    exact o.other u ux (fun i => h.1 (i ▸ uv')) (fun i => h.2 (i ▸ uv'))
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (extensions_pos P)
  let S := Finset.univ.filter (fun u : P => u ≠ x ∧ u ≤ v)
  have ne : S.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,vx,le_rfl⟩⟩
  obtain ⟨u,hu,earliest⟩ := S.exists_min_image f ne
  obtain ⟨ux,uv⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨t,tx,tu⟩ := desc u ux uv
  exact (mem_extensions.mp hf tu).not_ge (earliest t (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,tx,tu.le.trans uv⟩))

end Aigner
