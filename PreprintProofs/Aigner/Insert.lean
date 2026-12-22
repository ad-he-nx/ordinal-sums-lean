module

public import PreprintProofs.Aigner.Slots

@[expose] public section

/-! Construction and uniqueness of an insertion in a prescribed slot. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {a b c : P}

omit [Fintype P] in
lemma Frame.points (h : Frame R a b c) (u : P) :
    u = a ∨ u = b ∨ u = c ∨ ∃ t : Subtype R, u = t.val := by
  by_cases r : R u
  · exact .inr (.inr (.inr ⟨⟨u,r⟩,rfl⟩))
  rw [h.rem] at r
  by_cases x : u = a
  · exact .inl x
  by_cases y : u = b
  · exact .inr (.inl y)
  exact .inr (.inr (.inl (by by_contra z; exact r ⟨x,y,z⟩)))

lemma Frame.insert (h : Frame R a b c) (g : Ranks (Subtype R)) (j : Slot R) :
    ∃ f : Ranks P, Placed f g a b c j := by
  let r (u : P) := if ha : u = a then 0 else if hb : u = b then 1 else if hc : u = c
    then j.val+2 else skip j.val (g ⟨u,(h.rem u).mpr ⟨ha,hb,hc⟩⟩).val+2
  have ra : r a = 0 := by simp [r]
  have rb : r b = 1 := by simp [r,h.ab.symm]
  have rc : r c = j.val+2 := by simp [r,h.ac.symm,h.bc.symm]
  have rt (u : Subtype R) : r u.val = skip j.val (g u).val+2 := by
    obtain ⟨x,y,z⟩ := (h.rem _).mp u.property
    simp [r,x,y,z]
  have bounded (u : P) : r u < Fintype.card P := by
    rw [← h.card]
    rcases h.points u with rfl | rfl | rfl | ⟨v,rfl⟩
    · rw [ra]; omega
    · rw [rb]; omega
    · rw [rc]; omega
    · rw [rt,skip]; split <;> omega
  have inj : Function.Injective r := by
    intro u v e
    rcases h.points u with rfl | rfl | rfl | ⟨m,rfl⟩ <;>
      rcases h.points v with rfl | rfl | rfl | ⟨n,rfl⟩ <;>
        simp only [ra,rb,rc,rt] at e <;> try rfl
    all_goals try omega
    · have := skip_ne j.val (g n).val
      omega
    · have := skip_ne j.val (g m).val
      omega
    · have same := (skip_mono j.val).injective (Nat.add_right_cancel e)
      rw [g.injective (Fin.ext same)]
  let F : P → Fin (Fintype.card P) := fun u => ⟨r u,bounded u⟩
  have bi : Function.Bijective F := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ e => inj (congrArg Fin.val e),(Fintype.card_fin _).symm⟩
  exact ⟨Equiv.ofBijective F bi,ra,rb,rc,rt⟩

lemma Frame.unique (h : Frame R a b c) {g : Ranks (Subtype R)} {j : Slot R} {f k : Ranks P}
    (a₁ : Placed f g a b c j) (a₂ : Placed k g a b c j) : f = k := by
  ext u
  rcases h.points u with rfl | rfl | rfl | ⟨v,rfl⟩
  · exact a₁.first.trans a₂.first.symm
  · exact a₁.second.trans a₂.second.symm
  · exact a₁.third.trans a₂.third.symm
  · exact (a₁.rest v).trans (a₂.rest v).symm

omit [PartialOrder P] in
lemma Placed.recover {g k : Ranks (Subtype R)} {i j : Slot R} {f : Ranks P}
    (a₁ : Placed f g a b c i) (a₂ : Placed f k a b c j) : g = k ∧ i = j := by
  have e : i = j := Fin.ext (Nat.add_right_cancel (a₁.third.symm.trans a₂.third))
  subst j
  refine ⟨?_,rfl⟩
  apply Equiv.ext
  intro u
  exact Fin.ext ((skip_mono i.val).injective
    (Nat.add_right_cancel ((a₁.rest u).symm.trans (a₂.rest u))))

end Aigner.Runs
