module

public import Neighbor.Coordinates

@[expose] public section

/-!
Overlay the first profile and a translate of the second. Where the
permitted intervals for two coordinates overlap strictly, the same
profile has to be uppermost at both coordinates. Switching one component
preserves the underlying intervals, so the component can be found again.
-/
namespace Neighbor
open Finset
open scoped Classical
noncomputable section

namespace Switch
variable {ι : Type*} {A : Finset ι} {R : ι → ι → Prop} {x a b : ι} {f g : ι → ℤ}

def Ordered (A : Finset ι) (R : ι → ι → Prop) (f : ι → ℤ) :=
  ∀ a ∈ A, ∀ b ∈ A, R a b → f a ≤ f b

def Touch (A : Finset ι) (R : ι → ι → Prop) (f g : ι → ℤ) (a b : ι) : Prop :=
  a ∈ A ∧ b ∈ A ∧
  ((R a b ∧ min (f b) (g b) < max (f a) (g a)) ∨
   (R b a ∧ min (f a) (g a) < max (f b) (g b)))

def Reach (A : Finset ι) (R : ι → ι → Prop) (f g : ι → ℤ) (x : ι) :=
  Relation.ReflTransGen (Touch A R f g) x

theorem up (h : Reach A R f g x a) (ab : Touch A R f g a b) : Reach A R f g x b :=
  Relation.ReflTransGen.tail h ab

theorem flip (h : Touch A R f g a b) : Touch A R f g b a :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem sign (hf : Ordered A R f) (hg : Ordered A R g) (origin : f x < g x)
    (h : Reach A R f g x a) : f a < g a := by
  induction h with
  | refl => exact origin
  | @tail a b _ edge ih =>
    obtain ⟨ha,hb,h|h⟩ := edge
    · have := hf a ha b hb h.1
      have := hg a ha b hb h.1
      omega
    · have := hf b hb a ha h.1
      have := hg b hb a ha h.1
      omega

def lower (A : Finset ι) (R : ι → ι → Prop) (x : ι) (f g : ι → ℤ) (a : ι) : ℤ :=
  if Reach A R f g x a then g a else f a

def upper (A : Finset ι) (R : ι → ι → Prop) (x : ι) (f g : ι → ℤ) (a : ι) : ℤ :=
  if Reach A R f g x a then f a else g a

theorem ordered (hf : Ordered A R f) (hg : Ordered A R g) :
    Ordered A R (lower A R x f g) ∧ Ordered A R (upper A R x f g) := by
  have pair : ∀ a ∈ A, ∀ b ∈ A, R a b →
      lower A R x f g a ≤ lower A R x f g b ∧ upper A R x f g a ≤ upper A R x f g b := by
    intro a ha b hb ab
    have d := hf a ha b hb ab
    have e := hg a ha b hb ab
    unfold lower upper
    by_cases h : min (f b) (g b) < max (f a) (g a)
    · have t : Touch A R f g a b := ⟨ha,hb,.inl ⟨ab,h⟩⟩
      have u : Reach A R f g x a ↔ Reach A R f g x b :=
        ⟨fun i => up i t,fun i => up i (flip t)⟩
      rw [u];split <;> omega
    split <;> split <;> omega
  exact ⟨fun a ha b hb h => (pair a ha b hb h).1,fun a ha b hb h => (pair a ha b hb h).2⟩

theorem saved (x : ι) (f g : ι → ℤ) (a : ι) :
    min (lower A R x f g a) (upper A R x f g a) = min (f a) (g a) ∧
    max (lower A R x f g a) (upper A R x f g a) = max (f a) (g a) := by
  unfold lower upper
  split <;> omega

theorem recover {p q : ι → ℤ}
    (e : ∀ a ∈ A, lower A R x f g a = lower A R x p q a)
    (d : ∀ a ∈ A, upper A R x f g a = upper A R x p q a) :
    ∀ a ∈ A, f a = p a ∧ g a = q a := by
  have h : ∀ a ∈ A, min (f a) (g a) = min (p a) (q a) ∧ max (f a) (g a) = max (p a) (q a) := by
    intro a ha
    have u := saved (A:=A) (R:=R) x f g a
    rw [e a ha,d a ha] at u
    have v := saved (A:=A) (R:=R) x p q a
    exact ⟨u.1.symm.trans v.1,u.2.symm.trans v.2⟩
  have edge : Touch A R f g = Touch A R p q := by
    funext a b
    apply propext
    unfold Touch
    refine and_congr_right fun ha => and_congr_right fun hb => ?_
    rw [(h a ha).1,(h a ha).2,(h b hb).1,(h b hb).2]
  intro a ha
  have E := e a ha
  have D := d a ha
  unfold lower Reach at E
  unfold upper Reach at D
  rw [edge] at E D
  split at E <;> rename_i s <;> simp only [s,↓reduceIte] at D <;> exact ⟨by omega,by omega⟩

end Switch

end
end Neighbor

