module

public import PreprintProofs.Aigner.Insert

@[expose] public section

/-! The inverse map erases the first two places and removes the slot
of the postponed point. Neither ties nor boundary slots are ignored. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {a b c : P}

lemma Frame.extract (h : Frame R a b c) {f : Ranks P} (hf : f ∈ starts a b) :
    ∃ g ∈ extensions (Subtype R), ∃ j ∈ slots c g, Placed f g a b c j := by
  obtain ⟨mono,ha,hb⟩ := mem_starts.mp hf
  have hc := late ha hb h.ac.symm h.bc.symm
  have sz := h.card
  let j : Slot R := ⟨(f c).val-2,by omega⟩
  have jc : (f c).val = j.val+2 := by dsimp only [j]; omega
  let s (u : Subtype R) := (f u.val).val-2
  have fs (u : Subtype R) : (f u.val).val = s u+2 := by
    obtain ⟨va,vb,_⟩ := (h.rem _).mp u.property
    have := late ha hb va vb
    unfold s
    omega
  have ne (u : Subtype R) : s u ≠ j.val := by
    intro e
    have eq : f u.val = f c := Fin.ext (by rw [fs,jc,e])
    exact ((h.rem _).mp u.property).2.2 (f.injective eq)
  have bd (u : Subtype R) : undo j.val (s u) < Fintype.card (Subtype R) := by
    have := ne u
    have := fs u
    unfold undo
    split <;> omega
  let G (u : Subtype R) : Fin (Fintype.card (Subtype R)) := ⟨_,bd u⟩
  have place (u : Subtype R) : (f u.val).val = skip j.val (G u).val+2 := by
    dsimp only [G]
    rw [skip_eq (ne u),fs]
  have inj : Function.Injective G := by
    intro u v e
    apply Subtype.ext
    apply f.injective
    exact Fin.ext (by rw [place,place,e])
  have bi := (Fintype.bijective_iff_injective_and_card G).mpr ⟨inj,(Fintype.card_fin _).symm⟩
  let g := Equiv.ofBijective G bi
  refine ⟨g,mem_extensions.mpr ?_,j,mem_slots.mpr ?_,ha,hb,jc,place⟩
  · intro u v uv
    have lt := Fin.lt_def.mp (mono (show u.val < v.val from uv))
    rw [place,place] at lt
    exact Fin.lt_def.mpr ((skip_mono j.val).lt_iff_lt.mp (Nat.lt_of_add_lt_add_right lt))
  · intro u cu
    have lt := Fin.lt_def.mp (mono cu)
    rw [jc,place] at lt
    change j.val ≤ (G u).val
    rw [skip] at lt
    split at lt <;> omega

/-- Count or sum any statistic over a fixed starting pair by first
choosing the extension on R and then the insertion slot. -/
theorem Frame.total (h : Frame R a b c) {M : Type} [AddCommMonoid M]
    (F : Ranks P → M) (G : Ranks (Subtype R) → Slot R → M)
    (value : ∀ f g j, Placed f g a b c j → F f = G g j) :
    ∑ f ∈ starts a b, F f = ∑ g ∈ extensions (Subtype R), ∑ j ∈ slots c g, G g j := by
  choose ins good using h.insert
  symm
  rw [← Finset.sum_sigma (extensions (Subtype R)) (fun g => slots c g)
    (fun p => G p.fst p.snd)]
  refine Finset.sum_bij (fun p _ => ins p.fst p.snd) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hg,hj⟩ := Finset.mem_sigma.mp hp
    exact Placed.mono h (good _ _) (mem_extensions.mp hg) hj
  · rintro ⟨g,i⟩ _ ⟨k,j⟩ _ e
    change ins g i = ins k j at e
    have p : Placed (ins k j) g a b c i := e ▸ good g i
    obtain ⟨rfl,rfl⟩ := p.recover (good k j)
    rfl
  · intro f hf
    obtain ⟨g,hg,j,hj,p⟩ := h.extract hf
    exact ⟨⟨g,j⟩,Finset.mem_sigma.mpr ⟨hg,hj⟩,h.unique (good _ _) p⟩
  · intro p _
    exact (value _ _ _ (good _ _)).symm

theorem Frame.count (h : Frame R a b c) :
    (starts a b).card = (extensions (Subtype R)).card +
      ∑ g ∈ extensions (Subtype R), run c g := by
  have sum := h.total (fun _ => (1:ℕ)) (fun _ _ => 1) (fun _ _ _ _ => rfl)
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_slots,Finset.sum_add_distrib] using sum

end Aigner.Runs
