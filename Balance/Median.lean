module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Neighbour

@[expose] public section

/-! Every strict upper bound on the balance of all layer cuts produces
a median. No information about the locations of the medians is assumed. -/
namespace Balance

def below (f g : Row) (j : ℕ) : ℤ := dot (f.take j) g

def Sparse (f g : Row) : Prop :=
  ∀ j, 0 < j → j < f.length →
    den * below f g j < num * dot f g ∨
    den * (dot f g - below f g j) < num * dot f g

theorem at0_take (v : Row) (k i : ℕ) : at0 (v.take k) i = if i < k then at0 v i else 0 := by
  simp [at0,List.getD_eq_getElem?_getD,List.getElem?_take]
  split <;> simp_all

theorem linear_row (v x y g : Row) (p q : ℤ)
    (coord : ∀ i, at0 v i = p * at0 x i + q * at0 y i) :
    dot v g = p * dot x g + q * dot y g := by
  induction g generalizing v x y with
  | nil => simp
  | cons a g ih =>
    have z : ∀ u : Row, dot u (a::g) = at0 u 0*a + dot u.tail g := by
      intro u;cases u <;> simp [dot]
    have step : ∀ (u : Row) (i : ℕ), at0 u.tail i = at0 u (i+1) := by
      intro u i; cases u <;> simp
    rw [z,z,z,ih v.tail x.tail y.tail (by intro i; simp only [step]; exact coord _), coord 0]
    ring

theorem mask_left (f g : Row) (j : ℕ) :
    dot (mask false j f f) g = num * dot f g - den * below f g j := by
  unfold below
  rw [sub_eq_add_neg,← neg_mul]
  apply linear_row
  intro i
  rw [exact_mask,at0_take]
  simp [farther]
  split <;> ring

theorem mask_right (f g : Row) (j : ℕ) :
    dot (mask true j f f) g = num * dot f g - den * (dot f g - below f g (j+1)) := by
  unfold below
  rw [show num * dot f g - den * (dot f g - dot (f.take (j+1)) g) =
    (num-den) * dot f g + den * dot (f.take (j+1)) g by ring]
  apply linear_row
  intro i
  rw [exact_mask,at0_take]
  simp [farther]
  split_ifs <;> first | omega | ring

theorem positive_dot {f g : Row} (hf : positive f) (hg : positive g) (h : 0 < f.length)
    (e : g.length=f.length) : 0 < dot f g := by
  induction f generalizing g with
  | nil => simp at h
  | cons a f ih =>
    cases g with
    | nil => simp at e
    | cons b g =>
      have pa : 0 < a := hf 0 (by simp)
      have pb : 0 < b := hg 0 (by simp)
      simp only [List.length_cons,Nat.succ.injEq] at e
      rw [dot]
      apply add_pos_of_pos_of_nonneg (mul_pos pa pb)
      by_cases h : 0 < f.length
      · exact (ih (fun i hi => hf (i+1) (by simpa)) (fun i hi => hg (i+1) (by simpa)) h e).le
      · rw [show f=[] from List.length_eq_zero_iff.mp (by omega)]
        simp [dot]

theorem first_change {p : ℕ → Prop} {n : ℕ} (z : p 0) (last : ¬p n) :
    ∃ i, i < n ∧ p i ∧ ¬p (i+1) := by
  classical
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases t : p n
    · exact ⟨n,by omega,t,last⟩
    · obtain ⟨j,hj,a,b⟩ := ih t
      exact ⟨j,by omega,a,b⟩

theorem median {f g : Row} (sp : Sparse f g) (tot : 0 < dot f g) :
    ∃ m, m < f.length ∧ Sides f g m := by
  let p (i : ℕ) := den * below f g i < num * dot f g
  have npos : 0 < num := by decide
  have h0 : p 0 := by simpa [p,below,dot] using mul_pos npos tot
  have h1 : ¬ p f.length := by
    simp [p,below,den,num]
    omega
  obtain ⟨m,hm,low,high⟩ := first_change h0 h1
  refine ⟨m,hm,?_⟩
  intro r
  cases r with
  | false => rw [mask_left]; exact sub_pos.mpr low
  | true =>
    rw [mask_right]
    apply sub_pos.mpr
    by_cases h : m+1 < f.length
    · exact (sp (m+1) (by omega) h).resolve_left high
    · rw [show m+1=f.length by omega]
      simpa [below] using mul_pos npos tot

def Corridor : ℕ → List Step → Prop
  | a, [] => a = 1
  | a, s::w => 2 ≤ a ∧ Corridor (a+s.right-s.left) w

def AllSparse (w : List Step) (f : Row) : Prop :=
  ∀ u v, w = u++v → Sparse (forward u f) (backward v [1])

theorem sparse_trail {w f} (c : Corridor (List.length f) w)
    (pf : positive f) (lc : LC f) (sp : AllSparse w f) :
    ∃ m, Trail w f (backward w [1]) m := by
  induction w generalizing f with
  | nil =>
    have e : f.length = 1 := c
    have tot := positive_dot pf pos_one (by omega) e.symm
    obtain ⟨m,hm,a⟩ := median (sp [] [] rfl) tot
    change m < f.length at hm
    have good : Good f [1] m := ⟨e.symm,hm,pf,pos_one,a,by intros;omega⟩
    exact ⟨m,Trail.done good e⟩
  | cons s w ih =>
    obtain ⟨len,next⟩ := (show 2 ≤ f.length ∧ Corridor (f.length+s.right-s.left) w from c)
    have pf' := pf.push s (by omega)
    obtain ⟨j,t⟩ := ih (by simpa only [len_push]) pf' (lc.push pf s) (by
      intro u v hw
      exact sp (s::u) v (by simp [hw]))
    have hh := t.good
    have hlen : 0 < (backward w [1]).length := by rw [hh.size]; exact Nat.zero_lt_of_lt hh.member
    have pg := hh.posG.push s.dual hlen
    have sz := dual_width hh.size (by omega)
    have tot := positive_dot pf pg (by omega) sz
    obtain ⟨m,hm,a⟩ := median (sp [] (s::w) rfl) tot
    obtain ⟨good,inc⟩ := good_back pf hm lc a hh
    exact ⟨m,Trail.more good len inc t⟩
#print axioms sparse_trail
end Balance
