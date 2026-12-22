module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Enclosing

@[expose] public section

/-! The excluded family is characterized exactly: it has no pair
strictly better than one third. Nonchains attain one third or better. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

open Step

theorem third_word {s : Step} (hs : s=L ∨ s=R) (d : ℝ) :
    HasOver d [U,s,D] ↔ d < 1/3 := by
  constructor
  · rintro ⟨u,v,i,e,p,q,a,b⟩
    have parts : u=[] ∨ u=[U] ∨ u=[U,s] ∨ u=[U,s,D] := by
      have h := congrArg (List.take u.length) e
      rw [List.take_left] at h
      have n := congrArg List.length e
      simp only [List.length_append,List.length_cons,List.length_nil] at n
      have : u.length=0 ∨ u.length=1 ∨ u.length=2 ∨ u.length=3 := by omega
      rcases this with k|k|k|k <;> rw [k] at h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
      exact Or.inr (Or.inr (Or.inr h.symm))
    rcases parts with rfl|rfl|rfl|rfl
    · simp at q;omega
    · simp at e
      subst v
      have t : i=1 := by change i < 2 at q;omega
      subst i
      rcases hs with rfl|rfl <;>
        norm_num [forward,backward,push,Step.dual,pairwiseSum,dot,below] at a b <;> linarith
    · simp at e
      subst v
      have t : i=1 := by rcases hs with rfl|rfl <;> change i < 2 at q <;> omega
      subst i
      rcases hs with rfl|rfl <;>
        norm_num [forward,backward,push,Step.dual,pairwiseSum,dot,below] at a b <;> linarith
    rcases hs with rfl|rfl <;> change i < 1 at q <;> omega
  intro lt
  refine ⟨[U],[s,D],1,rfl,by decide,by decide,?_⟩
  rcases hs with rfl|rfl <;>
    norm_num [forward,backward,push,Step.dual,pairwiseSum,dot,below] <;>
    constructor <;> linarith

theorem Component.three_value {I J A : Finset α} (c : Component I J) (ch : Two A)
    (s : J.card-I.card=3) (d : ℝ) :
    HasOver d (piece A I J) ↔ d < 1/3 := by
  obtain ⟨w,e,len,t⟩ := c.shape ch (by omega)
  rw [e]
  have l : w.length=2 := by omega
  obtain ⟨a,b,rfl⟩ : ∃ a b, w=[a,b] := by
    match w with
    | [a,b] => exact ⟨a,b,rfl⟩
    | [] | [_] | _::_::_::_ => simp at l
  have z : (a=L ∨ a=R) ∧ b=D := by
    cases a <;> cases b <;> simp [Corridor,Step.left,Step.right] at t ⊢
  rw [z.2]
  exact third_word z.1 d

theorem Pagoda.no_pair {A : Finset α} (p : Pagoda α) (ch : Two A) :
    ¬HasPair α (1/3) := by
  intro h
  obtain ⟨I,J,c,sz,o⟩ := ch.pair_component (by norm_num) h
  have e := card_sdiff_of_subset c.strict.1
  rcases p I J c with n|t
  · omega
  have s := t.size
  exact (lt_irrefl _) ((c.three_value ch (by omega) _).mp o)

theorem width_two_gap {A : Finset α} (ch : Two A) :
    HasPair α lam ↔ ¬ Pagoda α := by
  refine ⟨?_,nonpagoda_lower ch⟩
  rintro ⟨x,y,ne,a,b⟩ p
  have q : 1/3 < lam := by linarith [lam_bounds.1]
  exact p.no_pair ch ⟨x,y,ne,q.trans a,q.trans b⟩

theorem width_two_thirds {A : Finset α} (ch : Two A) (nc : Nonchain α)
    {d : ℝ} (hd : d < 1/3) : HasPair α d := by
  by_cases h : Pagoda α
  · obtain ⟨k,hk,w⟩ := ch.some_wide nc
    obtain ⟨I,J,c,l,r⟩ := enclosing hk w
    have e := card_sdiff_of_subset c.strict.1
    rcases h I J c with one|t
    · omega
    have s := t.size
    exact c.lift ch ((c.three_value ch (by omega) _).mpr hd)
  obtain ⟨x,y,ne,a,b⟩ := nonpagoda_lower ch h
  have q : d < lam := by linarith [lam_bounds.1]
  exact ⟨x,y,ne,q.trans a,q.trans b⟩

#print axioms width_two_gap
end
end Balance
