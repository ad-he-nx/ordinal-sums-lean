module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Crossing

@[expose] public section

namespace Balance

theorem slide {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (lc : a*c ≤ b^2)
    (u : gap * (b+c) < num * (a+b)) : gap*c < num*b := by
  apply lt_of_mul_lt_mul_right _ (by exact add_nonneg ha hb.le : 0 ≤ a+b)
  have z := mul_lt_mul_of_pos_right u hb
  simp only [num,gap] at z ⊢
  nlinarith

theorem good_back {f g : Row} {m j : ℕ} {s : Step} (pf : positive f)
    (mem : m < f.length) (lc : LC f)
    (sides : Sides f (push s.dual g) m) (next : Good (push s f) g j) :
    Good f (push s.dual g) m ∧ (j+s.left=m ∨ j+s.left=m+1) := by
  have hf : 0 < f.length := by omega
  have size := next.size
  have left := crossing_left sides next.sides pf hf size next.posG
  have right := crossing_right sides next.sides pf hf size next.posG
  have inc : j+s.left=m ∨ j+s.left=m+1 := by
    by_cases h : j+s.left ≤ m
    · exact Or.inl (left h).1
    · exact Or.inr (right (by omega)).1
  have glen : 0 < g.length := by rw [size]; exact lt_of_le_of_lt (Nat.zero_le _) next.member
  refine ⟨⟨dual_width size hf,mem,pf,next.posG.push _ glen,sides,?_⟩,inc⟩
  intro i ix nei
  have bounds := step01 s
  have h0 := next.member
  rcases inc with hj|hj
  · have h := (left hj.le).2
    rcases nei with h1|rfl
    · rw [← h1,at0_cons_succ] at h; rwa [← h1]
    · have hmid : j+1 < (push s f).length := by rw [len_push]; omega
      have r := next.adjacent (j+1) hmid (.inr rfl)
      rw [push_at _ _ _ hmid,push_at _ _ _ h0,
          show j+1+s.left=m+1 by omega,hj,at0_cons_succ] at r
      exact slide (pf.prev m) (pf m mem) (lc m) r
  · have h := (right hj.ge).2
    rcases nei with h1|rfl
    · have hmid : j-1 < (push s f).length := by omega
      have r := next.adjacent (j-1) hmid (.inl (by omega))
      rw [push_at _ _ _ hmid,push_at _ _ _ h0,
          show j-1+s.left=m by omega,hj,at0_cons_succ,
          add_comm (at0 (0::f) m),add_comm (at0 f m) (at0 f (m+1))] at r
      have t := slide (pf.nonneg (m+1)) (pf m mem)
        (show at0 f (m+1)*at0 (0::f) m ≤ at0 f m^2 by rw [mul_comm]; exact lc m) r
      rw [← h1,at0_cons_succ] at t
      rwa [← h1]
    · exact h

end Balance
