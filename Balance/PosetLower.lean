module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Index

@[expose] public section

/-! Probabilistic form of the lower bound on indecomposable posets.
The quantifiers here are over arbitrary finite partially ordered sets.
The uniform probability is defined by literal counts of lists. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

def chance (x y : α) : ℝ := (wins x y : ℝ) / (E (univ : Finset α) : ℝ)

def HasPair (α : Type*) [PartialOrder α] [DecidableEq α] [Fintype α] (d : ℝ) : Prop :=
  ∃ x y : α, x ≠ y ∧ d < chance x y ∧ d < chance y x

def Over (d : ℝ) (f g : Row) (i : ℕ) : Prop :=
  0 < i ∧ i < f.length ∧ d * (dot f g:ℝ) < (below f g i:ℝ) ∧
    d * (dot f g:ℝ) < ((dot f g - below f g i:ℤ):ℝ)

def HasOver (d : ℝ) (w : List Step) : Prop :=
  ∃ u v i, w = u++v ∧ Over d (forward u [1]) (backward v [1]) i

omit [Fintype α] in
theorem realE_pos (S : Finset α) : (0:ℝ) < (E S:ℝ) := by exact_mod_cast E_pos S

theorem Two.from_cut {A : Finset α} (ch : Two A) {d : ℝ}
    (h : HasOver d (encode A)) : HasPair α d := by
  obtain ⟨u,v,i,e,hi,len,al,ar⟩ := h
  obtain ⟨hk,f,g⟩ := ch.rows_split e
  rw [f,FR_len] at len
  rw [f,g] at al ar
  obtain ⟨x,hx,y,hy,r,idx⟩ := ch.pair_at hk hi len
  obtain ⟨p,q⟩ := ch.frequencies hx hy hk idx r len.le
  refine ⟨x,y,fun ex => mem_compl.mp hy (ex ▸ hx),?_,?_⟩
  · rw [chance,lt_div_iff₀ (realE_pos _),q,←ch.total hk]
    exact ar
  rw [chance,lt_div_iff₀ (realE_pos _),p,←ch.total hk]
  exact al

/-- A nontrivial two-chain poset with no proper ordinal decomposition
and with size other than three has a pair strictly better than λ. -/
theorem finite_width_two {A : Finset α} (ch : Two A) (ind : Indecomp α)
    (size : 2 ≤ Fintype.card α) (ne : Fintype.card α ≠ 3) :
    ∃ x y : α, x ≠ y ∧ lam < chance x y ∧ lam < chance y x :=
  ch.from_cut (ch.cut ind size ne)

#print axioms finite_width_two
end
end Balance
