module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Limited

@[expose] public section

/-! A Boolean test with a proof of soundness. For a given cut all four
corners must pass with the same orientation. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

def four (s : Bool) (i : ℕ) (a b x y : Row) :=
  decide (0 < margin s i a x) && decide (0 < margin s i a y) &&
  decide (0 < margin s i b x) && decide (0 < margin s i b y)

def testLayer (a b x y : Row) : Bool :=
  decide (a.length=x.length) &&
  (List.range a.length).all (fun i => decide (i=0) || four false i a b x y || four true i a b x y)

def rectangle : List Step → Row → Row → Row → Row → Bool
  | [], a,b,x,y => testLayer a b x y
  | s::w, a,b,x,y =>
      testLayer a b (backward (s::w) x) (backward (s::w) y) &&
      rectangle w (push s a) (push s b) x y

theorem four_sound {a b v x y w : Row} (m : Mix a b v) (n : Mix x y w)
    {s : Bool} {i : ℕ} (h : four s i a b x y) : 0 < margin s i v w := by
  simp only [four,Bool.and_eq_true,decide_eq_true_eq] at h
  exact four_corners m n h.1.1.1 h.1.1.2 h.1.2 h.2

theorem margin_no_over {f g : Row} {i : ℕ} (p : 0 < dot f g)
    (over : Over lam f g i) (s : Bool) (h : 0 < margin s i f g) : False := by
  obtain ⟨-,-,l,r⟩ := over
  have hp := mul_lt_mul_of_pos_right lam_bounds.1
    (show (0:ℝ) < (dot f g:ℝ) by exact_mod_cast p)
  have conv : (0:ℝ) < (margin s i f g:ℝ) := by exact_mod_cast h
  cases s <;> simp only [margin,Bool.false_eq_true,ite_false,ite_true] at conv <;>
    push_cast at l r conv <;> linarith

theorem layer_sound {a b v x y w : Row} (m : Mix a b v) (n : Mix x y w)
    (h : testLayer a b x y) : AtMost lam v w := by
  simp only [testLayer,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true] at h
  refine ⟨m.left.symm.trans (h.1.trans n.left),?_⟩
  intro p i over
  rcases h.2 i (m.left.symm ▸ over.2.1) with (z|s)|s
  · exact (ne_of_gt over.1) z
  · exact margin_no_over p over false (four_sound m n s)
  exact margin_no_over p over true (four_sound m n s)

theorem rectangle_sound {a b f x y g : Row} (m : Mix a b f) (n : Mix x y g)
    {w : List Step} (h : rectangle w a b x y) : Limited lam w f g := by
  induction w generalizing a b f with
  | nil =>
    intro u v eq
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact layer_sound m n h
  | cons s w ih =>
    rw [rectangle,Bool.and_eq_true] at h
    exact Limited.cons (layer_sound m (n.backward _) h.1) (ih (m.push s) h.2)

end
end Balance
