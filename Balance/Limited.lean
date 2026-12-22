module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.PosetUpper
public import Balance.Mix

@[expose] public section

/-! Compose estimates for blocks and reflect them in the central layer. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

def AtMost (d : ℝ) (f g : Row) : Prop :=
  f.length=g.length ∧ (0 < dot f g → ∀ i, ¬ Over d f g i)

def Limited (d : ℝ) (w : List Step) (f g : Row) : Prop :=
  ∀ u v, w=u++v → AtMost d (forward u f) (backward v g)

theorem AtMost.flip {d f g} (h : AtMost d f g) : AtMost d g f := by
  refine ⟨h.1.symm,?_⟩
  intro pos i v
  rw [dot_flip] at pos
  rw [Over,dot_flip,below_flip,←h.1] at v
  exact h.2 pos i v

theorem AtMost.mono {d d' f g} (h : AtMost d f g) (le : d ≤ d') : AtMost d' f g := by
  refine ⟨h.1,?_⟩
  rintro pos i ⟨a,b,c,e⟩
  have m := mul_le_mul_of_nonneg_right le (show (0:ℝ) ≤ (dot f g:ℝ) by exact_mod_cast pos.le)
  exact h.2 pos i ⟨a,b,m.trans_lt c,m.trans_lt e⟩

theorem Limited.mono {d d' w f g} (h : Limited d w f g) (le : d ≤ d') : Limited d' w f g :=
  fun u v eq => (h u v eq).mono le

theorem Limited.singleton {d f g s} (h : AtMost d f (push s.dual g))
    (e : AtMost d (push s f) g) : Limited d [s] f g := by
  intro u v eq
  match u with
  | [] => simp at eq;subst v;exact h
  | [a] => simp at eq;obtain ⟨rfl,rfl⟩ := eq;exact e
  | _::_::_ => simp at eq

theorem Limited.cons {d f g w s} (h : AtMost d f (backward (s::w) g))
    (e : Limited d w (push s f) g) : Limited d (s::w) f g := by
  intro u v eq
  rcases List.cons_eq_append_iff.mp eq with ⟨rfl,rfl⟩|⟨u',rfl,a⟩
  · exact h
  exact e _ _ a

theorem Limited.append {d f g u v} (h : Limited d u f (backward v g))
    (e : Limited d v (forward u f) g) : Limited d (u++v) f g := by
  intro x y eq
  rcases List.append_eq_append_iff.mp eq with ⟨z,rfl,ez⟩|⟨z,ez,rfl⟩
  · rw [fwd_append];exact e _ _ ez
  rw [back_append];exact h _ _ ez

def reflect (w : List Step) := w.reverse.map Step.dual

@[simp] theorem reflect_nil : reflect []=[] := rfl
@[simp] theorem reflect_cons (s w) : reflect (s::w) = reflect w ++ [s.dual] := by
  simp [reflect]
@[simp] theorem reflect_append (u v) : reflect (u++v) = reflect v ++ reflect u := by
  simp [reflect]
@[simp] theorem reflect_len (u) : (reflect u).length=u.length := by simp [reflect]
@[simp] theorem dual_twice (s : Step) : s.dual.dual = s := by cases s <;> rfl
@[simp] theorem reflect_twice (w) : reflect (reflect w) = w := by
  induction w <;> simp_all

theorem forward_reflect (w f) : forward (reflect w) f = backward w f := by
  induction w with
  | nil => rfl
  | cons s w ih => rw [reflect_cons,fwd_append,ih];rfl

theorem backward_reflect (w f) : backward (reflect w) f = forward w f := by
  rw [←forward_reflect,reflect_twice]

theorem Limited.reflect {d w f g} (h : Limited d w f g) :
    Limited d (Balance.reflect w) g f := by
  intro u v eq
  have a := congrArg Balance.reflect eq
  rw [reflect_twice,reflect_append] at a
  have e := (h _ _ a).flip
  rwa [forward_reflect,backward_reflect] at e

theorem Two.limited {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {A : Finset α} (ch : Two A) {d : ℝ} (pos : 0 ≤ d)
    (h : Limited d (encode A) [1] [1]) : ¬HasPair α d := by
  intro pair
  obtain ⟨u,v,i,eq,over⟩ := (ch.all_pairs pos).mp pair
  obtain ⟨hk,f,g⟩ := ch.rows_split eq
  have p : 0 < dot (forward u [1]) (backward v [1]) := by
    rw [f,g,ch.total hk];exact E_pos _
  exact (h u v eq).2 p i over

end
end Balance
