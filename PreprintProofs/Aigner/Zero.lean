module

public import PreprintProofs.Aigner.Moments

@[expose] public section

/-! If the mean run length vanishes, the initial three points
form an ordinal summand. Otherwise both types of first point occur. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

@[instance_reducible] def cutOrder (R : P → Prop)
    (up : ∀ a b, a ≤ b → R a → R b) : PartialOrder P where
  le a b := a ≤ b ∨ (¬ R a ∧ R b)
  lt a b := (a ≤ b ∨ (¬ R a ∧ R b)) ∧ ¬(b ≤ a ∨ (¬ R b ∧ R a))
  le_refl _ := Or.inl le_rfl
  le_trans a b c ab bc := by
    rcases ab with l | ⟨na,rb⟩ <;> rcases bc with r | ⟨nb,rc⟩
    · exact .inl (l.trans r)
    · exact .inr ⟨fun h => nb (up _ _ l h),rc⟩
    · exact .inr ⟨na,up _ _ r rb⟩
    · exact (nb rb).elim
  le_antisymm a b ab ba := by
    rcases ab with l | ⟨na,rb⟩ <;> rcases ba with r | ⟨nb,ra⟩
    · exact le_antisymm l r
    · exact (nb (up _ _ l ra)).elim
    · exact (na (up _ _ r rb)).elim
    · exact (nb rb).elim

lemma extend_cut (R : P → Prop) (up : ∀ a b, a ≤ b → R a → R b) :
    ∃ f ∈ extensions P, ∀ u v, ¬ R u → R v → f u < f v := by
  obtain ⟨e,he⟩ := @Equiv.exists_isLinearExtension P (cutOrder R up) _
  have hs (a b : P) (ab : a ≤ b ∨ (¬ R a ∧ R b)) : e.symm a ≤ e.symm b := by
    apply he
    change e (e.symm a) ≤ e (e.symm b) ∨ (¬R (e (e.symm a)) ∧ R (e (e.symm b)))
    simpa using ab
  refine ⟨e.symm,mem_extensions.mpr ?_,?_⟩
  · intro a b l
    exact lt_of_le_of_ne (hs _ _ (.inl l.le)) (e.symm.injective.ne l.ne)
  intro u v nu rv
  exact lt_of_le_of_ne (hs _ _ (.inr ⟨nu,rv⟩))
    (e.symm.injective.ne (fun h => nu (h.symm ▸ rv)))

theorem no_run {R : P → Prop} {c : P}
    (h : (∑ g ∈ extensions (Subtype R), run c g) = 0) (v : Subtype R) : c < v.val := by
  by_contra hv
  obtain ⟨g,hg,all⟩ := extend_cut (fun u : Subtype R => c < u.val)
    (fun _ _ ab ca => ca.trans_le ab)
  rw [← Finset.sum_erase_add _ _ hg] at h
  have pos : 0 < run c g := by
    obtain ⟨w,hw⟩ := g.surjective ⟨0,by have := (g v).isLt; omega⟩
    exact (run_spec c g 0).mpr ⟨w,by rw [hw],fun u hu =>
      lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp (all v u hv hu))⟩
  omega

theorem splits (o : Opening x y z) (e : EqualStarts x y z) (zero : t x y z = 0)
    (v : P) (hv : rest x y z v) : x < v ∧ y < v ∧ z < v := by
  have pos : (0:ℚ) < (extensions (Rem x y z)).card := by
    exact_mod_cast extensions_pos (Rem x y z)
  have tu : totalU x y z = 0 := by
    unfold t at zero
    have := (div_eq_zero_iff.mp zero).resolve_right pos.ne'
    exact_mod_cast this
  have tv := (equal_runs o e).symm.trans tu
  exact ⟨(o.successors e _ hv.1 hv.2.1).1,no_run (R:=rest x y z) (c:=y) tv ⟨v,hv⟩,
    no_run (R:=rest x y z) (c:=z) tu ⟨v,hv⟩⟩

theorem exclusive (o : Opening x y z) (e : EqualStarts x y z) (g : Ranks (Rem x y z)) :
    U g = 0 ∨ V g = 0 := by
  by_contra! h
  obtain ⟨u,hu,only⟩ := (run_spec z g 0).mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨v,hv,only'⟩ := (run_spec y g 0).mp (Nat.pos_of_ne_zero h.2)
  have he : u = v := g.injective (Fin.ext (hu.trans hv.symm))
  subst v
  obtain ⟨ux,uy,uz⟩ := u.property
  rcases (o.successors e u.val ux uy).2 uz with a|b
  · exact (only' u a).ne hu.symm
  · exact (only u b).ne hu.symm

end Aigner.Runs
