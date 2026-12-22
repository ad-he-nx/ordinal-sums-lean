module

public import Neighbor.Sharp
public import Neighbor.Size
public import Neighbor.Envelope

@[expose] public section

/-! The exact gap and the inclusive one-third assertion for neighbors. -/
namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}

variable {r : α → ℕ}

theorem third (w : WidthLE2 α) (g : GoodList r) (nc : Nonchain α) :
    ∃ a b, Next r a b ∧ 1/3 ≤ chance a b ∧ 1/3 ≤ chance b a := by
  by_cases e : Pagoda α
  · have all : ∀ d : ℝ, 0 ≤ d → d < 1/3 → Near r d := by
      intro d pos low
      exact (transfer w g pos (by linarith)).mpr ((Balance.third_iff α w nc d e).mpr low)
    let S := (univ : Finset (α × α)).filter fun p => Next r p.1 p.2
    let val := fun p : α × α => min (chance p.1 p.2) (chance p.2 p.1)
    obtain ⟨x,y,n,p,q⟩ := all 0 le_rfl (by norm_num)
    have mem : (x,y) ∈ S := mem_filter.mpr ⟨mem_univ _,n⟩
    obtain ⟨⟨a,b⟩,m,h⟩ := exists_max_image S val ⟨_,mem⟩
    have low : 1/3 ≤ val (a,b) := by
      by_contra bad
      have u : 0 ≤ val (a,b) := le_trans (show 0 ≤ val (x,y) from le_min p.le q.le) (h (x,y) mem)
      obtain ⟨i,j,z,f,d⟩ := all (val (a,b)) u (lt_of_not_ge bad)
      exact (lt_min f d).not_ge (h (i,j) (mem_filter.mpr ⟨mem_univ _,z⟩))
    exact ⟨a,b,(mem_filter.mp m).2,le_min_iff.mp low⟩
  obtain ⟨a,b,n,p,q⟩ := (gap_iff w g).mpr e
  exact ⟨a,b,n,by linarith [lam_bounds.1],by linarith [lam_bounds.1]⟩

/-- If the best neighboring balance is at most 7/20, every best
pair in the entire order is consecutive. -/
theorem every_maximizer (w : WidthLE2 α) (g : GoodList r) (nc : Nonchain α)
    (low : ¬ Near r (7/20)) {a b : α} (ab : r a < r b)
    (best : ∀ i j : α, i ≠ j → min (chance i j) (chance j i) ≤ min (chance a b) (chance b a)) :
    Next r a b := by
  obtain ⟨x,y,h,u,v⟩ := third w g nc
  have ne : x ≠ y := fun e => h.1.ne (congrArg r e)
  have p := ((le_min u v).trans (best x y ne)).trans (min_le_right _ _)
  have pos : 0 < chance b a := by linarith only [p]
  obtain ⟨l,m,s⟩ := occurs le_rfl pos
  have no : ¬ a ≤ b := fun t => s.not_ge (one_order t m)
  by_contra gap
  obtain ⟨i,j,_,_,n,f⟩ := improve w g low ab no gap
  exact f.not_ge (best i j (fun e => n.1.ne (congrArg r e)))

end
end Neighbor

