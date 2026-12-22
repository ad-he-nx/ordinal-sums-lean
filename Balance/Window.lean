module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Family

@[expose] public section

/-! Interval bounds for the forward and backward counts at the joins. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

open Step

def Window (lo hi : ℤ) (v : Row) : Prop :=
  ∃ x y : ℤ, v = [x,y] ∧ 0 < x ∧ lo*x ≤ 1000*y ∧ 1000*y ≤ hi*x

theorem Window.weaken {a b c d v} (h : Window a b v) (l : c ≤ a) (u : b ≤ d) :
    Window c d v := by
  obtain ⟨x,y,rfl,p,q,r⟩ := h
  exact ⟨x,y,rfl,p,(mul_le_mul_of_nonneg_right l p.le).trans q,
    r.trans (mul_le_mul_of_nonneg_right u p.le)⟩

theorem Window.mix {a b v} (h : Window a b v) (lt : a < b) :
    Mix [1000,a] [1000,b] v := by
  obtain ⟨x,y,rfl,p,q,r⟩ := h
  exact mix_of_bounds lt p q r

theorem Q_forward (x y : ℤ) : forward Q [x,y] = [45*x+33*y,24*x+18*y] := by
  simp [Q,forward,push,pairwiseSum]
  constructor <;> ring

theorem Q_backward (x y : ℤ) : backward Q [x,y] = [45*x+24*y,33*x+18*y] := by
  simp [Q,backward,Step.dual,push,pairwiseSum]
  constructor <;> ring

theorem middle_counts (x y : ℤ) :
    forward middle [x,y] = [2*x+y,x+2*y] ∧ backward middle [x,y] = [2*x+y,x+2*y] := by
  simp [middle,forward,backward,Step.dual,push,pairwiseSum]
  constructor <;> ring

theorem after_first : Window 536 538 (forward Q seedRow) := by
  rw [seedRow,Q_forward]
  exact ⟨_,_,rfl,by decide,by decide,by decide⟩

theorem after_Q {v} (h : Window 536 538 v) : Window 536 538 (forward Q v) := by
  obtain ⟨x,y,rfl,p,q,r⟩ := h
  rw [Q_forward]
  exact ⟨_,_,rfl,by omega,by omega,by omega⟩

theorem before_Q {v} (h : Window 738 819 v) : Window 738 739 (backward Q v) := by
  obtain ⟨x,y,rfl,p,q,r⟩ := h
  rw [Q_backward]
  exact ⟨_,_,rfl,by omega,by omega,by omega⟩

theorem after_half (n : ℕ) : Window 536 538 (forward (halfWord (n+1)) [1]) := by
  induction n with
  | zero => simpa [halfWord,copies,fwd_append,P_counts] using after_first
  | succ n ih =>
    rw [halfWord,copies_append,←List.append_assoc,fwd_append]
    exact after_Q ih

def halfRow (n : ℕ) := forward (halfWord (n+1)) [1]
def reflectedRow (n : ℕ) := backward middle (halfRow n)
def pEnd (n : ℕ) := backward (copies (n+1)) (reflectedRow n)

theorem from_middle (n : ℕ) : Window 817 819 (reflectedRow n) := by
  have h : Window 536 538 (halfRow n) := after_half n
  obtain ⟨x,y,e,p,q,r⟩ := h
  rw [reflectedRow,e,(middle_counts x y).2]
  exact ⟨_,_,rfl,by omega,by omega,by omega⟩

theorem before_copies {v} (h : Window 738 819 v) (n : ℕ) :
    Window 738 819 (backward (copies n) v) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [copies,back_append]
    exact (before_Q ih).weaken le_rfl (by decide)

theorem at_P (n : ℕ) : Window 738 739 (pEnd n) := by
  rw [pEnd,copies,back_append]
  exact before_Q (before_copies ((from_middle n).weaken (by decide) le_rfl) _)

theorem middle_ok {v} (h : Window 536 538 v) : Limited lam middle v v :=
  rectangle_sound (h.mix (by decide)) (h.mix (by decide)) mid_test

theorem copies_ok {f g} (hf : Window 536 538 f) (hg : Window 738 819 g) (n : ℕ) :
    Limited lam (copies n) f g := by
  induction n generalizing f with
  | zero =>
    intro u v eq
    simp [copies] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have t := rectangle_sound (hf.mix (by decide)) (hg.mix (by decide))
      (w:=[]) (by decide +kernel)
    exact t [] [] rfl
  | succ n ih =>
    rw [copies]
    exact Limited.append (rectangle_sound (hf.mix (by decide))
        ((before_copies hg n).mix (by decide)) q_test)
      (ih (after_Q hf))

theorem periods_ok {g} (hg : Window 738 819 g) (n : ℕ) :
    Limited lam (copies (n+1)) seedRow g := by
  rw [copies]
  exact Limited.append (rectangle_sound (mix_self seedRow)
      ((before_copies hg n).mix (by decide)) q_first_test)
    (copies_ok after_first hg n)

end
end Balance
