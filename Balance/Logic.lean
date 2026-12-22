module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Corridor

@[expose] public section

/-! Soundness of individual rejections. A certificate only supplies indices
and coefficients. No count, state or unexplored branch is trusted. -/
namespace Balance
open Step

def blocked (c : Box) (i : ℕ) : Bool :=
  decide (c.lo.length ≤ c.m) ||
  (decide (i < c.lo.length) && (decide (c.m+1=i) || decide (i+1=c.m)) &&
    decide (num * at0 c.hi c.m ≤ gap * at0 c.lo i))

theorem Fits.unblocked {c : Box} {f g m} (h : Fits c f g m) (a : Good f g m)
    (i : ℕ) : blocked c i ≠ true := by
  intro z
  simp only [blocked,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    h.loSize,h.center] at z
  rcases z with bad|⟨⟨ix,step⟩,zz⟩
  · exact (not_le.mpr a.member) bad
  have w := a.adjacent i ix step.symm
  obtain ⟨p,q,hp,hq,br⟩ := h.bracket
  have v := (br i).1
  have u := (br m).2
  have r := mul_le_mul_of_nonneg_left zz hp.le
  have t := mul_lt_mul_of_pos_left w hq
  simp only [num,gap] at r t
  nlinarith

def incompatible (p q : ℕ) : Row → Row → Bool
  | [],[] => true
  | x::v,y::w => decide ((q:ℤ)*x+(p:ℤ)*y ≤ 0) && incompatible p q v w
  | _,_ => false

theorem rejected {p q : ℕ} {x y g : Row} (pos : positive g)
    (h : incompatible p q x y = true) :
    (q:ℤ)*dot x g + (p:ℤ)*dot y g ≤ 0 := by
  induction g generalizing x y with
  | nil => simp
  | cons a g ih =>
    cases x <;> cases y <;> simp only [incompatible,Bool.and_eq_true,decide_eq_true_eq] at h
    · simp [dot]
    · contradiction
    · contradiction
    · have ha : 0 < a := pos 0 (by simp)
      have z := ih (fun i hi => pos (i+1) (by simp [hi])) h.2
      have t := mul_nonpos_of_nonpos_of_nonneg h.1 ha.le
      simp only [dot]
      nlinarith

def contradicted (c : Box) (i j p q : ℕ) : Bool :=
  match c.rows[i]?,c.rows[j]? with
  | some a, some b => decide (0 < q) && incompatible p q a b
  | _,_ => false

theorem Fits.consistent {c : Box} {f g m} (h : Fits c f g m) (a : Good f g m)
    (i j p q : ℕ) : contradicted c i j p q ≠ true := by
  intro hc
  unfold contradicted at hc
  split at hc
  · rename_i x y hi hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    have hx := (h.inequalities x (List.mem_of_getElem? hi)).2
    have hy := (h.inequalities y (List.mem_of_getElem? hj)).2
    have q0 : (0:ℤ)<q := by omega
    have p0 : (0:ℤ)≤p := by omega
    exact (not_lt.mpr (rejected a.posG hc.2)) (add_pos_of_pos_of_nonneg
      (mul_pos q0 hx) (mul_nonneg p0 hy.le))
  · contradiction

def gate (c : Box) (j : ℕ) : Bool :=
  match c.rows[j]? with
  | some [a,b] => decide (0 < b) && decide (33*b ≤ -50*a)
  | _ => false

def pastGate (g : Row) : Prop := 33 * at0 g 0 < 50 * at0 g 1

theorem Fits.pass {c : Box} {f g m} (h : Fits c f g m) (z : Good f g m)
    {j : ℕ} (accept : gate c j = true) : g.length = 2 ∧ pastGate g := by
  unfold gate at accept
  split at accept
  · rename_i a b hv
    have hh := h.inequalities [a,b] (List.mem_of_getElem? hv)
    have sz : g.length = 2 := z.size.trans hh.1.symm
    refine ⟨sz,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at accept
    have x0 := z.posG 0 (by omega)
    have s := mul_le_mul_of_nonneg_right accept.2 x0.le
    have y := hh.2
    have u : dot [a,b] g = a*at0 g 0 + b*at0 g 1 := by
      match g with
      | [] => simp at sz
      | [_] => simp at sz
      | i::k::t => simp [dot]
    rw [u] at y
    apply lt_of_mul_lt_mul_left _ accept.1.le
    nlinarith
  · contradiction

def finish (g : Row) : Prop := g.length = 2 ∧ pastGate g
def Reached (goal except : Option (List Step)) (w : List Step) (f g : Row) : Prop :=
  except = some w ∨ ∃ v r z, goal = some v ∧ w = v ++ r ∧ g = backward v z ∧
    Trail r (forward v f) z 0 ∧ finish z

def eat (s : Step) : Option (List Step) → Option (List Step)
  | some (x::xs) => if s=x then some xs else none
  | _ => none

theorem eat_eq {s q u} (e : eat s q = some u) : q = some (s::u) := by
  unfold eat at e
  split at e
  · split at e
    · simp at e
      subst_vars; rfl
    · contradiction
  · contradiction

theorem Reached.pull {s a b w f g}
    (r : Reached (eat s a) (eat s b) w (push s f) g) :
    Reached a b (s::w) f (push s.dual g) := by
  rcases r with e|⟨v,r,z,hv,rfl,rfl,t,p⟩
  · exact Or.inl (eat_eq e)
  · exact Or.inr ⟨s::v,r,z,eat_eq hv,rfl,rfl,t,p⟩
end Balance
