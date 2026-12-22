module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Ideals

@[expose] public section

/-! A self-contained width-two case of Dilworth's theorem. Take a
minimal a, a maximal b ≥ a and try deleting this chain. Unless the
remainder is a chain, two incomparable survivors split the instance
into two proper subinstances with common anchors. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [PartialOrder α] [DecidableEq α]

def WidthLE2 (α : Type*) [PartialOrder α] : Prop :=
  ∀ x y z : α, (x ≤ y ∨ y ≤ x) ∨ (x ≤ z ∨ z ≤ x) ∨ (y ≤ z ∨ z ≤ y)

def PairCover (S : Finset α) : Prop := ∃ X Y, S=X ∪ Y ∧ InChain X ∧ InChain Y

theorem PairCover.align {S : Finset α} {x y : α} (h : PairCover S)
    (sx : x ∈ S) (sy : y ∈ S) (xy : ¬x ≤ y) (yx : ¬y ≤ x) :
    ∃ X Y, S=X ∪ Y ∧ InChain X ∧ InChain Y ∧ x ∈ X ∧ y ∈ Y := by
  obtain ⟨X,Y,rfl,u,v⟩ := h
  rcases mem_union.mp sx with a|a
  · exact ⟨X,Y,rfl,u,v,a,(mem_union.mp sy).resolve_left (fun yx' =>
      (u a yx').elim xy yx)⟩
  exact ⟨Y,X,union_comm _ _,v,u,a,(mem_union.mp sy).resolve_right (fun yy =>
    (v a yy).elim xy yx)⟩

theorem anchors_glue {X Y : Finset α} {x y : α} (u : InChain X) (v : InChain Y)
    (sx : x ∈ X) (tx : x ∈ Y) (xy : ¬x ≤ y) (yx : ¬y ≤ x)
    (lo : ∀ p ∈ X, p ≤ x ∨ p ≤ y) (hi : ∀ p ∈ Y, x ≤ p ∨ y ≤ p) :
    InChain (X ∪ Y) := by
  have cross : ∀ p ∈ X, ∀ q ∈ Y, p ≤ q := by
    intro p px q qy
    have a : p ≤ x := by
      rcases u px sx with l|l
      · exact l
      exact (lo p px).resolve_right (fun a => xy (l.trans a))
    have b : x ≤ q := by
      rcases v tx qy with l|l
      · exact l
      exact (hi q qy).resolve_right (fun a => yx (a.trans l))
    exact a.trans b
  intro p q hp hq
  rcases mem_union.mp hp with a|a <;> rcases mem_union.mp hq with b|b
  · exact u a b
  · exact Or.inl (cross p a q b)
  · exact Or.inr (cross q b p a)
  exact v a b

theorem WidthLE2.cover (width : WidthLE2 α) (S : Finset α) : PairCover S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨∅,∅,by simp,by simp [InChain],by simp [InChain]⟩
    obtain ⟨a,amin⟩ := exists_minimal ne
    obtain ⟨b,ab,bmax⟩ := S.exists_le_maximal amin.1
    let T := S \ {a,b}
    by_cases h : InChain T
    · have sub : ({a,b} : Finset α) ⊆ S := insert_subset amin.1 (singleton_subset_iff.mpr bmax.1)
      refine ⟨{a,b},T,(union_sdiff_of_subset sub).symm,?_,h⟩
      intro i j hi hj
      simp at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [ab]
    unfold InChain at h
    push Not at h
    obtain ⟨x,y,hx,hy,xy,yx⟩ := h
    simp only [T,mem_sdiff,mem_insert,mem_singleton,not_or] at hx hy
    let D := S.filter (fun t => t ≤ x ∨ t ≤ y)
    let U := S.filter (fun t => x ≤ t ∨ y ≤ t)
    have bd : b ∉ D := by
      intro e
      rcases (mem_filter.mp e).2 with l|l
      · exact hx.2.2 (le_antisymm (bmax.2 hx.1 l) l)
      exact hy.2.2 (le_antisymm (bmax.2 hy.1 l) l)
    have au : a ∉ U := by
      intro e
      rcases (mem_filter.mp e).2 with l|l
      · exact hx.2.1 (le_antisymm l (amin.2 hx.1 l))
      exact hy.2.1 (le_antisymm l (amin.2 hy.1 l))
    have e : S = D ∪ U := by
      ext t
      have := width x y t
      simp only [mem_union,D,U,mem_filter]
      tauto
    have dl := ih D ⟨filter_subset _ _,fun sub => bd (sub bmax.1)⟩
    have ul := ih U ⟨filter_subset _ _,fun sub => au (sub amin.1)⟩
    obtain ⟨X,Y,d,u,v,m,n⟩ := dl.align (x:=x) (y:=y)
      (by simp [D,hx.1]) (by simp [D,hy.1]) xy yx
    obtain ⟨X',Y',d',u',v',m',n'⟩ := ul.align (x:=x) (y:=y)
      (by simp [U,hx.1]) (by simp [U,hy.1]) xy yx
    have low : ∀ i ∈ X ∪ Y, i ≤ x ∨ i ≤ y := by
      rw [←d];exact fun _ hm => (mem_filter.mp hm).2
    have high : ∀ i ∈ X' ∪ Y', x ≤ i ∨ y ≤ i := by
      rw [←d'];exact fun _ hm => (mem_filter.mp hm).2
    refine ⟨X ∪ X',Y ∪ Y',?_,anchors_glue u u' m m' xy yx
      (fun i h => low i (mem_union_left _ h)) (fun i h => high i (mem_union_left _ h)),
      anchors_glue v v' n n' yx xy
        (fun i h => (low i (mem_union_right _ h)).symm)
        (fun i h => (high i (mem_union_right _ h)).symm)⟩
    rw [e,d,d']
    ext; simp only [mem_union];tauto

variable [Fintype α]

theorem WidthLE2.two (width : WidthLE2 α) : ∃ A : Finset α, Two A := by
  obtain ⟨A,B,e,a,b⟩ := width.cover univ
  refine ⟨A,a,?_⟩
  have sub : Aᶜ ⊆ B := by
    intro x h
    have hx : x ∈ A ∪ B := e ▸ mem_univ x
    exact (mem_union.mp hx).resolve_left (mem_compl.mp h)
  intro x y hx hy
  exact b (sub hx) (sub hy)

theorem Two.width {A : Finset α} (c : Two A) : WidthLE2 α := by
  intro x y z
  by_cases a : x ∈ A
  · by_cases b : y ∈ A
    · exact Or.inl (c.first a b)
    by_cases d : z ∈ A
    · exact Or.inr (Or.inl (c.first a d))
    exact Or.inr (Or.inr (c.second (mem_compl.mpr b) (mem_compl.mpr d)))
  by_cases b : y ∈ A
  · by_cases d : z ∈ A
    · exact Or.inr (Or.inr (c.first b d))
    exact Or.inr (Or.inl (c.second (mem_compl.mpr a) (mem_compl.mpr d)))
  exact Or.inl (c.second (mem_compl.mpr a) (mem_compl.mpr b))

end
end Balance
