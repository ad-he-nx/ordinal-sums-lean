module

public import PreprintProofs.Aigner.Opening
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-! Section 3, the insertion law. With the first two points fixed,
place the postponed point in a slot of the remaining extension.
Slots are numbered from zero, including the slot at the end. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {a b c : P}

structure Frame (R : P → Prop) (a b c : P) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  rem : ∀ u, R u ↔ u ≠ a ∧ u ≠ b ∧ u ≠ c
  first : ∀ u, ¬ u < a
  second : ∀ u, u < b → u = a
  third : ∀ u, u < c → u = a ∨ u = b

lemma Frame.card (h : Frame R a b c) : Fintype.card (Subtype R) + 3 = Fintype.card P := by
  have he : (Finset.univ.filter fun u => ¬ R u) = {a,b,c} := by
    ext v
    simp [h.rem]
    tauto
  have e := Finset.card_filter_add_card_filter_not (s:=Finset.univ) R
  rw [he,Finset.card_univ] at e
  simpa [Fintype.card_subtype,h.ab,h.ac,h.bc] using e

def skip (j t : ℕ) := if t < j then t else t+1
def undo (j s : ℕ) := if s < j then s else s-1

theorem skip_mono (j : ℕ) : StrictMono (skip j) := by
  intro u v h
  unfold skip
  split_ifs <;> omega

theorem skip_ne (j t : ℕ) : skip j t ≠ j := by unfold skip; split <;> omega
theorem skip_eq {s j : ℕ} (h : s ≠ j) : skip j (undo j s) = s := by
  unfold skip undo
  split_ifs <;> omega

abbrev Slot (R : P → Prop) := Fin (Fintype.card (Subtype R)+1)

noncomputable def slots (c : P) (g : Ranks (Subtype R)) : Finset (Slot R) :=
  Finset.univ.filter (fun j => ∀ u : Subtype R, c < u.val → j.val ≤ (g u).val)

noncomputable def run (c : P) (g : Ranks (Subtype R)) := (slots c g).card-1

lemma mem_slots {g : Ranks (Subtype R)} {j : Slot R} :
    j ∈ slots c g ↔ ∀ u : Subtype R, c < u.val → j.val ≤ (g u).val := by
  simp only [slots,Finset.mem_filter,Finset.mem_univ,true_and]

lemma card_slots (c : P) (g : Ranks (Subtype R)) : (slots c g).card = 1+run c g := by
  have nz : (slots c g).Nonempty :=
    ⟨0,mem_slots.mpr (fun _ _ => Nat.zero_le _)⟩
  have := Finset.card_pos.mpr nz
  unfold run
  omega

noncomputable def starts (a b : P) := (extensions P).filter
  (fun f => (f a).val = 0 ∧ (f b).val = 1)

lemma mem_starts {f : Ranks P} :
    f ∈ starts a b ↔ StrictMono f ∧ (f a).val = 0 ∧ (f b).val = 1 := by
  simp only [starts,Finset.mem_filter,mem_extensions]

omit [PartialOrder P] in
lemma late {f : Ranks P} {v : P} (ha : (f a).val = 0) (hb : (f b).val = 1)
    (va : v ≠ a) (vb : v ≠ b) : 2 ≤ (f v).val := by
  have h : (f v).val ≠ (f a).val := fun e => f.injective.ne va (Fin.ext e)
  have k : (f v).val ≠ (f b).val := fun e => f.injective.ne vb (Fin.ext e)
  omega

/-- An insertion is specified by its ranks. -/
structure Placed (f : Ranks P) (g : Ranks (Subtype R)) (a b c : P) (j : Slot R) : Prop where
  first : (f a).val = 0
  second : (f b).val = 1
  third : (f c).val = j.val+2
  rest : ∀ u : Subtype R, (f u.val).val = skip j.val (g u).val+2

lemma Placed.mono {f : Ranks P} {g : Ranks (Subtype R)} {j : Slot R}
    (h : Frame R a b c) (p : Placed f g a b c j) (hg : StrictMono g)
    (hj : j ∈ slots c g) : f ∈ starts a b := by
  refine mem_starts.mpr ⟨?_,p.first,p.second⟩
  intro u v uv
  have va : v ≠ a := fun e => h.first u (e ▸ uv)
  by_cases vb : v = b
  · subst v
    rw [h.second _ uv]
    exact Fin.lt_def.mpr (by rw [p.first,p.second]; decide)
  have vl := late p.first p.second va vb
  by_cases ua : u = a
  · exact Fin.lt_def.mpr (by rw [ua,p.first]; omega)
  by_cases ub : u = b
  · exact Fin.lt_def.mpr (by rw [ub,p.second]; omega)
  have vc : v ≠ c := fun e => (h.third u (e ▸ uv)).elim ua ub
  let V : Subtype R := ⟨v,(h.rem v).mpr ⟨va,vb,vc⟩⟩
  have rv : (f v).val = skip j.val (g V).val+2 := p.rest V
  apply Fin.lt_def.mpr
  rw [rv]
  by_cases uc : u = c
  · subst u
    have le := mem_slots.mp hj V uv
    rw [p.third,skip,ite_eq_right (not_lt.mpr le)]
    omega
  let U : Subtype R := ⟨u,(h.rem u).mpr ⟨ua,ub,uc⟩⟩
  have ru : (f u).val = skip j.val (g U).val+2 := p.rest U
  rw [ru]
  exact Nat.add_lt_add_right (skip_mono _ (Fin.lt_def.mp (hg (show U < V from uv)))) _

end Aigner.Runs
