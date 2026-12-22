module

public import Neighbor.Distances

@[expose] public section

/-! A comparison can move inwards whenever an intervening point
is comparable to either endpoint. This part works in arbitrary width. -/
namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}


variable {r : α → ℕ} {a b u v : α}

/-- Consecutive in the displayed order. This also allows gaps in the labels. -/
def Next (r : α → ℕ) (a b : α) : Prop :=
  r a < r b ∧ ¬ ∃ z, r a < r z ∧ r z < r b

def Terminal (r : α → ℕ) (a b : α) : Prop :=
  r a < r b ∧ ¬ a ≤ b ∧ ∀ z, r a < r z → r z < r b → ¬ a ≤ z ∧ ¬ z ≤ b

/-- A directed interior obstruction to extending an inversion event. -/
theorem witness (ba : ¬ b ≤ a) {z : α} (za : ¬ z ≤ a) (zb : ¬ z ≤ b) :
    ∃ l ∈ Ext univ, l.idxOf a < l.idxOf b ∧ l.idxOf b < l.idxOf z := by
  let k := fun x => if x ≤ a then (0:ℤ) else if x ≤ b then 1 else 2
  obtain ⟨l,hl⟩ := ext_nonempty (univ : Finset α)
  have f : ∀ x y, x < y → k x ≤ k y := by
    intro x y xy
    have := xy.le
    have ga : y ≤ a → x ≤ a := fun e => xy.le.trans e
    have gb : y ≤ b → x ≤ b := fun e => xy.le.trans e
    unfold k
    split_ifs <;> first | omega | solve_by_elim
  obtain ⟨m,hm,t⟩ := arrange hl k f
  exact ⟨m,hm,t _ _ (by simp [k,ba]),t _ _ (by simp [k,ba,za,zb])⟩

omit [DecidableEq α] [Fintype α] in
theorem order_lt (h : StrictMono r) (s : r a < r b) : ¬ b ≤ a :=
  fun l => s.not_ge (h.monotone l)

theorem chance_lt {D E : Finset (List α)} (p : D ⊂ E) :
    (D.card:ℝ) / (Ext (univ : Finset α)).card <
      (E.card:ℝ) / (Ext (univ : Finset α)).card :=
  div_lt_div_of_pos_right (by exact_mod_cast card_lt_card p)
    (Nat.cast_pos.mpr (card_pos.mpr (ext_nonempty _)))

theorem inward (h : StrictMono r) (ab : r a < r b) (no : ¬ a ≤ b)
    (notEnd : ¬ Terminal r a b) :
    ∃ u v, r a ≤ r u ∧ r u < r v ∧ r v ≤ r b ∧ r v - r u < r b - r a ∧
      ¬ u ≤ v ∧ ahead b a ⊂ ahead v u := by
  have t : ¬ ∀ z, r a < r z → r z < r b → ¬ a ≤ z ∧ ¬ z ≤ b :=
    fun d => notEnd ⟨ab,no,d⟩
  push Not at t
  obtain ⟨z,az,zb,q⟩ := t
  by_cases e : a ≤ z
  · have nz : ¬ z ≤ b := fun p => no (e.trans p)
    refine ⟨z,b,az.le,zb,le_rfl,by omega,nz,?_,?_⟩
    · intro l hl
      obtain ⟨m,g⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨m,g.trans_le (one_order e m)⟩
    intro sub
    obtain ⟨l,m,f,g⟩ := witness (order_lt h ab) (order_lt h az) nz
    exact f.asymm (mem_filter.mp (sub (mem_filter.mpr ⟨m,g⟩))).2
  have d : z ≤ b := q e
  refine ⟨a,z,le_rfl,az,zb.le,by omega,e,?_,?_⟩
  · intro l hl
    obtain ⟨m,g⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨m,(one_order d m).trans_lt g⟩
  intro sub
  obtain ⟨l,m,f,g⟩ := witness e (order_lt h zb) (order_lt h ab)
  exact g.asymm (mem_filter.mp (sub (mem_filter.mpr ⟨m,f⟩))).2

theorem shrink (h : StrictMono r) (ab : r a < r b) (no : ¬ a ≤ b) :
    ∃ u v, r a ≤ r u ∧ r v ≤ r b ∧ Terminal r u v ∧
      ahead b a ⊆ ahead v u ∧ (¬ Terminal r a b → ahead b a ⊂ ahead v u) := by
  generalize e : r b - r a = n
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases t : Terminal r a b
    · exact ⟨a,b,le_rfl,le_rfl,t,Subset.rfl,fun f => (f t).elim⟩
    obtain ⟨p,q,ap,pq,qb,lt,ne,sub⟩ := inward h ab no t
    obtain ⟨i,j,pi,jq,endp,s,_⟩ := ih _ (lt.trans_eq e) pq ne rfl
    exact ⟨i,j,ap.trans pi,jq.trans qb,endp,sub.1.trans s,
      fun _ => ⟨sub.1.trans s,fun g => sub.2 (s.trans g)⟩⟩

omit [DecidableEq α] [Fintype α] in
theorem terminal_next (w : WidthLE2 α) (h : StrictMono r) (t : Terminal r a b) : Next r a b := by
  refine ⟨t.1,?_⟩
  rintro ⟨z,az,zb⟩
  obtain ⟨l,q⟩ := t.2.2 z az zb
  rcases w a z b with (d|d)|(d|d)|(d|d)
  · exact l d
  · exact order_lt h az d
  · exact t.2.1 d
  · exact order_lt h t.1 d
  · exact q d
  · exact order_lt h zb d

/-- A complete local test for directed comparisons. -/
theorem local_test (h : StrictMono r) {q : ℝ} (pos : 0 ≤ q) :
    (∀ a b, r a < r b → chance b a ≤ q) ↔
      (∀ a b, Terminal r a b → chance b a ≤ q) := by
  refine ⟨fun f a b t => f a b t.1,?_⟩
  intro f a b ab
  by_contra! e
  obtain ⟨l,m,g⟩ := occurs pos e
  have no : ¬ a ≤ b := fun s => g.not_ge (one_order s m)
  obtain ⟨u,v,_,_,t,sub,_⟩ := shrink h ab no
  have c := f u v t
  rw [law] at e c
  have le : ((ahead b a).card:ℝ) / (Ext (univ : Finset α)).card ≤
      ((ahead v u).card:ℝ) / (Ext (univ : Finset α)).card :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)
  exact e.not_ge (le.trans c)

end
end Neighbor

