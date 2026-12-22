module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Logic

@[expose] public section
namespace Balance
open Step

inductive Code where
  | bad (i : ℕ)
  | dual (i j p q : ℕ)
  | ok (i : ℕ)
  | stop
  | fork (sub : List Code)

def slot : Step → ℕ
  | L => 0
  | U => 2
  | D => 4
  | R => 6

def check : ℕ → Code → Box → Option (List Step) → Option (List Step) → Bool
  | 0, _, _, _, _ => false
  | _+1, .bad i, c, _, _ => blocked c i
  | _+1, .dual i j p q, c, _, _ => contradicted c i j p q
  | _+1, .ok i, c, goal, _ => decide (goal = some []) && decide (c.m = 0) && gate c i
  | _+1, .stop, c, _, exc => decide (exc = some []) && decide (c.lo.length = 1)
  | fuel+1, .fork sub, c, goal, exc =>
    decide (2 ≤ c.lo.length) &&
      [L,U,D,R].all fun s => [0,1].all fun d =>
        decide (c.m + d < s.left) ||
          check fuel (sub.getD (slot s + d) .stop)
            (c.go s (c.m + d - s.left)) (eat s goal) (eat s exc)

set_option maxHeartbeats 500000 in
theorem sound {n u c a b w f g m} (hc : check n u c a b = true)
    (fit : Fits c f g m) (hw : Trail w f g m) : Reached a b w f g := by
  induction n generalizing u c a b w f g m with
  | zero => simp [check] at hc
  | succ n ih =>
    cases u with
    | bad i => exact (fit.unblocked hw.good i hc).elim
    | dual i j p q => exact (fit.consistent hw.good i j p q hc).elim
    | ok i =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq,fit.center] at hc
      have hm := hc.1.2
      subst m
      exact Or.inr ⟨[],w,g,hc.1.1,rfl,rfl,hw,fit.pass hw.good hc.2⟩
    | stop =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq,fit.loSize] at hc
      cases hw with
      | done _ _ => exact Or.inl hc.1
      | more _ sz _ _ => omega
    | fork sub =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
      have hl := fit.loSize
      cases hw with
      | done _ sz => omega
      | @more s r f0 g0 m0 j good sz step rest =>
        have hs := hc.2 s (by cases s <;> simp)
        have hcent := fit.center
        obtain ⟨d, hd, ed⟩ : ∃ d ∈ [0,1], c.m + d = j + s.left := by
          rcases step with a|a
          · exact ⟨0,by simp,by omega⟩
          · exact ⟨1,by simp,by omega⟩
        have h := hs d hd
        simp only [Bool.or_eq_true,decide_eq_true_eq] at h
        rcases h with h|h
        · omega
        · rw [show c.m + d - s.left = j by omega] at h
          exact (ih h (fit.go rest.good (by omega)) rest).pull
end Balance
