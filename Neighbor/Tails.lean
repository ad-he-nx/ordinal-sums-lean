module

public import Neighbor.Switch

@[expose] public section

namespace Neighbor
open Finset
open scoped Classical
noncomputable section
variable {Ω : Type*} {S : Finset Ω} {X : Ω → ℤ}
def upto (S : Finset Ω) (X : Ω → ℤ) (k : ℤ) := S.filter fun w => X w ≤ k
def atLevel (S : Finset Ω) (X : Ω → ℤ) (k : ℤ) := S.filter fun w => X w = k
def ConcaveCounts (S : Finset Ω) (X : Ω → ℤ) :=
  ∀ (k : ℤ), (upto S X (k-1)).card * (atLevel S X (k+1)).card ≤
    (atLevel S X k).card * (upto S X k).card
end
end Neighbor

namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}

open Switch
def signVal (s : Bool) (v : ℤ) := if s then v else -v
def direction (s : Bool) (a b : α) := if s then a ≤ b else b ≤ a
def profile (A : Finset α) (s : Bool) (c : ℤ) (l : List α) (a : α) :=
  signVal s (slot A l a) + c

variable {s : Bool} {c : ℤ}

theorem profile_order (ch : Two A) (hl : l ∈ Ext univ) (s : Bool) (c : ℤ) :
    Ordered A (direction s) (profile A s c l) := by
  intro a ha b hb rel
  cases s <;> simp only [profile,signVal,direction,Bool.false_eq_true,↓reduceIte] at rel ⊢
  · have := slot_mono ch hl b hb a ha rel;omega
  · have := slot_mono ch hl a ha b hb rel;omega

theorem profile_exists (ch : Two A) (hl : l ∈ Ext univ) (hm : m ∈ Ext univ)
    (v : α → ℤ)
    (d : ∀ a ∈ A, (profile A s c l a ≤ v a ∧ v a ≤ profile A s c m a) ∨
      (profile A s c m a ≤ v a ∧ v a ≤ profile A s c l a))
    (mon : Ordered A (direction s) v) :
    ∃ r ∈ Ext univ, ∀ a ∈ A, profile A s c r a = v a := by
  let u := fun a => signVal s (v a - c)
  have bd : ∀ a ∈ A, (slot A l a ≤ u a ∧ u a ≤ slot A m a) ∨
      (slot A m a ≤ u a ∧ u a ≤ slot A l a) := by
    intro a ha
    have := d a ha
    cases s <;> simp only [u,profile,signVal,Bool.false_eq_true,↓reduceIte] at * <;> omega
  have up : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → u a ≤ u b := by
    intro a ha b hb ab
    cases s
    · have h := mon b hb a ha ab
      change -(v a - c) ≤ -(v b - c)
      omega
    · have h := mon a ha b hb ab
      change v a - c ≤ v b - c
      omega
  obtain ⟨r,hr,h⟩ := realize ch hl hm u bd up
  refine ⟨r,hr,?_⟩
  intro a ha
  unfold profile
  rw [h a ha]
  cases s <;> simp [signVal,u]

theorem profile_unique (ch : Two A) (hl : l ∈ Ext univ) (hm : m ∈ Ext univ)
    (e : ∀ a ∈ A, profile A s c l a = profile A s c m a) : l = m := by
  apply unique ch hl hm
  intro a ha
  have := e a ha
  cases s <;> simp [profile,signVal] at this <;> exact this

theorem tails (ch : Two A) (hx : x ∈ A) (s : Bool) (c : ℤ) :
    ConcaveCounts (Ext univ) (fun l => profile A s c l x) := by
  let X := fun l => profile A s c l x
  let F := profile A s c
  let G := fun l a => F l a - 1
  let R : α → α → Prop := direction s
  intro k
  let D := upto (Ext univ) X (k-1) ×ˢ atLevel (Ext univ) X (k+1)
  let T := atLevel (Ext univ) X k ×ˢ upto (Ext univ) X k
  have run (w : ↥D) : ∃ z : ↥T, ∀ a ∈ A,
      F z.val.1 a = lower A R x (F w.val.1) (G w.val.2) a ∧
      G z.val.2 a = upper A R x (F w.val.1) (G w.val.2) a := by
    rcases w with ⟨⟨l,m⟩,hw⟩
    obtain ⟨u,v⟩ := mem_product.mp hw
    obtain ⟨hl,le⟩ := mem_filter.mp u
    obtain ⟨hm,eq⟩ := mem_filter.mp v
    change F l x ≤ k - 1 at le
    change F m x = k + 1 at eq
    have origin : F l x < G m x := by unfold G;omega
    have f : Ordered A R (F l) := profile_order ch hl _ _
    have g : Ordered A R (G m) := by
      intro a ha b hb ab
      have t : F m a ≤ F m b := profile_order ch hm s c a ha b hb ab
      unfold G;omega
    obtain ⟨p,q⟩ := ordered (x:=x) f g
    have B : ∀ a ∈ A, (F l a ≤ lower A R x (F l) (G m) a ∧
        lower A R x (F l) (G m) a ≤ F m a) ∨
        (F m a ≤ lower A R x (F l) (G m) a ∧ lower A R x (F l) (G m) a ≤ F l a) := by
      intro a ha
      unfold lower
      split
      · rename_i h
        have := sign f g origin h
        unfold G at *
        omega
      omega
    obtain ⟨l',hl',L⟩ := profile_exists ch hl hm _ B p
    have V : Ordered A R (fun a => upper A R x (F l) (G m) a + 1) :=
      fun a ha b hb h => by have := q a ha b hb h;dsimp only;omega
    have C : ∀ a ∈ A, (F l a ≤ upper A R x (F l) (G m) a + 1 ∧
        upper A R x (F l) (G m) a + 1 ≤ F m a) ∨
        (F m a ≤ upper A R x (F l) (G m) a + 1 ∧ upper A R x (F l) (G m) a + 1 ≤ F l a) := by
      intro a ha
      unfold upper
      split
      · rename_i h
        have := sign f g origin h
        unfold G at *
        omega
      unfold G
      omega
    obtain ⟨m',hm',M⟩ := profile_exists ch hl hm _ C V
    have e : Reach A R (F l) (G m) x x := .refl
    have l'x : X l' = k := by
      have t := L x hx
      rw [lower,ite_eq_left e] at t
      change F l' x = G m x at t
      change F l' x = k
      unfold G at t
      omega
    have m'x : X m' ≤ k := by
      have t := M x hx
      rw [upper,ite_eq_left e] at t
      change F m' x = F l x + 1 at t
      change F m' x ≤ k
      omega
    refine ⟨⟨(l',m'),mem_product.mpr ⟨mem_filter.mpr ⟨hl',l'x⟩,mem_filter.mpr ⟨hm',m'x⟩⟩⟩,?_⟩
    intro a ha
    refine ⟨L a ha,?_⟩
    change profile A s c m' a - 1 = upper A R x (F l) (G m) a
    rw [M a ha,add_sub_cancel_right]
  choose map h using run
  have uniq : Function.Injective map := by
    intro u v e
    have z := h u
    rw [e] at z
    have a1 := fun a ha => (z a ha).1.symm.trans (h v a ha).1
    have a2 := fun a ha => (z a ha).2.symm.trans (h v a ha).2
    have r := recover a1 a2
    obtain ⟨ul,um⟩ := mem_product.mp u.property
    obtain ⟨vl,vm⟩ := mem_product.mp v.property
    apply Subtype.ext
    apply Prod.ext
    · exact profile_unique ch (mem_filter.mp ul).1 (mem_filter.mp vl).1 fun a ha => (r a ha).1
    · apply profile_unique (s:=s) (c:=c) ch (mem_filter.mp um).1 (mem_filter.mp vm).1
      intro a ha
      exact sub_left_inj.mp ((r a ha).2)
  simpa only [D,T,card_product,X] using card_le_card_of_injective uniq

end
end Neighbor

