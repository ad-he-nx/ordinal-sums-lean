module

public import PreprintProofs.Aigner.Slots

@[expose] public section

/-! Identification of the three starts in §3 and the three frames
for their insertion formulas. Point z has no predecessor except x.
This follows from the equalities, without adding it to Opening. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

def rest (x y z v : P) := v ≠ x ∧ v ≠ y ∧ v ≠ z

omit [PartialOrder P] in
lemma initial_two {f : Ranks P} (lt : f x < f y)
    (after : ∀ v, v ≠ x → v ≠ y → f y < f v) :
    (f x).val = 0 ∧ (f y).val = 1 := by
  have he := Fin.lt_def.mp lt
  have h (u : P) : (f u).val = (f x).val ∨ (f y).val ≤ (f u).val := by
    by_cases ux : u = x
    · exact .inl (by rw [ux])
    by_cases uy : u = y
    · exact .inr (by rw [uy])
    exact .inr (Fin.lt_def.mp (after u ux uy)).le
  obtain ⟨a,ha⟩ := f.surjective ⟨0,by omega⟩
  obtain ⟨b,hb⟩ := f.surjective ⟨1,by omega⟩
  have l := h a
  have r := h b
  rw [ha] at l
  rw [hb] at r
  dsimp only at l r
  omega

lemma eq12 (o : Opening x y z) : starts x y = middle x y z := by
  ext f
  rw [mem_starts]
  refine ⟨fun h => ?_,fun h => ⟨(mem_middle.mp h).1,
    initial_two (mem_middle.mp h).2.1 (o.middle_first h)⟩⟩
  obtain ⟨hf,a,b⟩ := h
  have c := late a b o.xz.ne.symm o.yz.symm
  exact mem_middle.mpr ⟨hf,Fin.lt_def.mpr (by omega),Fin.lt_def.mpr (by omega)⟩

lemma eq21 (o : Opening x y z) (e : EqualStarts x y z) :
    starts y x = before y x := by
  ext f
  rw [mem_starts]
  refine ⟨fun h => mem_before.mpr ⟨h.1,Fin.lt_def.mpr (by rw [h.2.1,h.2.2]; decide)⟩,
    fun h => ?_⟩
  exact ⟨(mem_before.mp h).1,initial_two (mem_before.mp h).2
    (fun u uy ux => o.after_two e h u ux uy)⟩

lemma eq13 (o : Opening x y z) : starts x z = before z y := by
  ext f
  rw [mem_starts]
  constructor
  · rintro ⟨hf,a,b⟩
    have hy := late a b o.xy.symm o.yz
    exact mem_before.mpr ⟨hf,Fin.lt_def.mpr (by omega)⟩
  intro h
  obtain ⟨hf,zy⟩ := mem_before.mp h
  refine ⟨hf,initial_two (hf o.xz) ?_⟩
  rcases o.earliest hf with a | b
  · exact (zy.not_ge (a z o.xz.ne.symm)).elim
  exact fun v vx vz => lt_of_le_of_ne (b v vx) (f.injective.ne vz.symm)

lemma zpred (o : Opening x y z) (e : EqualStarts x y z) (v : P) (lt : v < z) : v = x := by
  have not_y : ¬ y < z := by
    intro yz
    have empty : before z y = ∅ := by
      ext f
      simp only [mem_before,Finset.notMem_empty,iff_false]
      exact fun h => h.2.asymm (h.1 yz)
    have h := e.oneThree
    change ((before z y).card:ℚ)/(extensions P).card = 1/3 at h
    rw [empty,Finset.card_empty] at h
    norm_num at h
  by_contra vx
  have vy : v ≠ y := fun eq => not_y (eq ▸ lt)
  rcases (o.successors e v vx vy).2 lt.ne with a | b
  · exact not_y (a.trans lt)
  · exact lt.asymm b

lemma frame12 (o : Opening x y z) (e : EqualStarts x y z) :
    Frame (rest x y z) x y z :=
  ⟨o.xy,o.xz.ne,o.yz,fun _ => Iff.rfl,o.min₁,fun u h => (o.min₂ u h).elim,
    fun u h => .inl (zpred o e u h)⟩

lemma frame21 (o : Opening x y z) (e : EqualStarts x y z) :
    Frame (rest x y z) y x z :=
  ⟨o.xy.symm,o.yz,o.xz.ne,fun _ => and_left_comm,o.min₂,fun u h => (o.min₁ u h).elim,
    fun u h => .inr (zpred o e u h)⟩

lemma frame13 (o : Opening x y z) (e : EqualStarts x y z) :
    Frame (rest x y z) x z y :=
  ⟨o.xz.ne,o.xy,o.yz.symm,fun _ => and_congr_right (fun _ => and_comm),
    o.min₁,zpred o e,fun u h => (o.min₂ u h).elim⟩

end Aigner.Runs
