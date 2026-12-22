module

public import PreprintProofs.PaperLib.LinearExtension
public import PreprintProofs.Aigner.Width

@[expose] public section

/-!
PaperLib enumerates the poset in increasing order. Here we invert its
bijections to count rank functions, and prescribe one extra comparison
by extending the partial order before invoking the existence theorem.
-/
namespace Aigner
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P]

abbrev Ranks (P : Type) [Fintype P] := P ≃ Fin (Fintype.card P)

lemma mem_extensions {f : Ranks P} : f ∈ extensions P ↔ StrictMono f := by
  simp [extensions]

theorem extension_count (P : Type) [Fintype P] [PartialOrder P] :
    (extensions P).card = Order.linearExtensionCount P := by
  rw [Order.linearExtensionCount_eq_card, extensions, ← Fintype.card_subtype]
  apply Fintype.card_congr
  exact
    { toFun := fun f => ⟨f.val.symm,Equiv.isLinearExtension_iff_strictMono_symm.mpr f.property⟩
      invFun := fun e => ⟨e.val.symm,Equiv.isLinearExtension_iff_strictMono_symm.mp e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma extensions_pos (P : Type) [Fintype P] [PartialOrder P] :
    0 < (extensions P).card := by
  rw [extension_count]
  exact Order.linearExtensionCount_pos P

/- Add u ≤ v and take the transitive closure. The given obstruction
is precisely what rules out a cycle. -/
@[instance_reducible] def reinforce (u v : P) (h : ¬ v ≤ u) : PartialOrder P where
  le a b := a ≤ b ∨ (a ≤ u ∧ v ≤ b)
  lt a b := (a ≤ b ∨ (a ≤ u ∧ v ≤ b)) ∧ ¬ (b ≤ a ∨ (b ≤ u ∧ v ≤ a))
  le_refl _ := Or.inl le_rfl
  le_trans a b c ab bc := by
    rcases ab with ab | ⟨au,vb⟩ <;> rcases bc with bc | ⟨bu,vc⟩
    · exact .inl (ab.trans bc)
    · exact .inr ⟨ab.trans bu,vc⟩
    · exact .inr ⟨au,vb.trans bc⟩
    · exact .inr ⟨au,vc⟩
  le_antisymm a b ab ba := by
    rcases ab with ab | ⟨au,vb⟩ <;> rcases ba with ba | ⟨bu,va⟩
    · exact le_antisymm ab ba
    · exact (h (va.trans (ab.trans bu))).elim
    · exact (h (vb.trans (ba.trans au))).elim
    · exact (h (vb.trans bu)).elim

theorem precedes {u v : P} (h : ¬ v ≤ u) :
    ∃ f ∈ extensions P, f u < f v := by
  obtain ⟨e,he⟩ := @Equiv.exists_isLinearExtension P (reinforce u v h) _
  have hs (a b : P) (ab : a ≤ b ∨ (a ≤ u ∧ v ≤ b)) : e.symm a ≤ e.symm b := by
    apply he
    change e (e.symm a) ≤ e (e.symm b) ∨ (e (e.symm a) ≤ u ∧ v ≤ e (e.symm b))
    simpa using ab
  refine ⟨e.symm,mem_extensions.mpr ?_,?_⟩
  · intro a b hab
    apply lt_of_le_of_ne _ (e.symm.injective.ne hab.ne)
    exact hs _ _ (.inl hab.le)
  · apply lt_of_le_of_ne _ (e.symm.injective.ne (fun huv => h huv.ge))
    exact hs _ _ (.inr ⟨le_rfl,le_rfl⟩)

theorem order_iff_all_extensions (u v : P) :
    u ≤ v ↔ ∀ f ∈ extensions P, f u ≤ f v := by
  constructor
  · exact fun h _ hf => (mem_extensions.mp hf).monotone h
  · intro a
    by_contra h
    obtain ⟨f,hf,lt⟩ := precedes h
    exact lt.not_ge (a f hf)

end Aigner
