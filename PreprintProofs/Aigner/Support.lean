module

public import PreprintProofs.Aigner.Moments

@[expose] public section

/-! No internal zeros in the rank distribution. Choose an extension,
with the specified rank, in which the rightmost preceding non-predecessor
is as far right as possible. It must be immediately before the point. -/
namespace Aigner.Tails
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y : P}

noncomputable def lower (x : P) := Finset.univ.filter (fun u => u < x)
noncomputable def base (x : P) := (lower x).card
noncomputable def pos (x : P) (i : ℕ) :=
  (extensions P).filter (fun f => (f x).val = i)

lemma mem_pos {f : Ranks P} {i : ℕ} : f ∈ pos x i ↔ StrictMono f ∧ (f x).val = i := by
  simp only [pos,Finset.mem_filter,mem_extensions]

noncomputable def prior (f : Ranks P) (x : P) :=
  Finset.univ.filter (fun u => f u < f x)

omit [PartialOrder P] in
lemma card_prior (f : Ranks P) (x : P) : (prior f x).card = (f x).val := by
  rw [← Finset.card_range (f x).val]
  apply Finset.card_bij (fun u _ => (f u).val)
  · intro u hu
    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hu).2)
  · intro u _ v _ h
    exact f.injective (Fin.ext h)
  · intro i hi
    have lt := Finset.mem_range.mp hi
    obtain ⟨u,hu⟩ := f.surjective ⟨i,lt.trans (f x).isLt⟩
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hu]; exact lt⟩,by rw [hu]⟩

lemma lower_rank {f : Ranks P} (h : StrictMono f) (x : P) : base x ≤ (f x).val := by
  rw [← card_prior]
  exact Finset.card_le_card (show lower x ⊆ prior f x from
    fun _ m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp m).2⟩)

lemma adjacent {f : Ranks P} (h : StrictMono f) (step : (f x).val+1 = (f y).val)
    (miss : ¬ x < y) : StrictMono (exchange x y f) := by
  intro u v uv
  have lt := Fin.lt_def.mp (h uv)
  simp only [exchange,Equiv.trans_apply,Fin.lt_def]
  by_cases ux : u = x
  · have vy : v ≠ y := fun e => miss (ux ▸ e ▸ uv)
    have vx : v ≠ x := uv.ne.symm.trans_eq ux
    rw [ux,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne vx vy]
    have n : (f v).val ≠ (f y).val := fun e => vy (f.injective (Fin.ext e))
    rw [ux] at lt
    omega
  by_cases uy : u = y
  · have vx : v ≠ x := by rintro rfl; rw [uy] at lt; omega
    have vy : v ≠ y := uv.ne.symm.trans_eq uy
    rw [uy,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne vx vy]
    rw [uy] at lt
    omega
  rw [Equiv.swap_apply_of_ne_of_ne ux uy]
  by_cases vx : v = x
  · rw [vx,Equiv.swap_apply_left]
    rw [vx] at lt
    omega
  by_cases vy : v = y
  · rw [vy,Equiv.swap_apply_right]
    rw [vy] at lt
    have n : (f u).val ≠ (f x).val := fun e => ux (f.injective (Fin.ext e))
    omega
  rw [Equiv.swap_apply_of_ne_of_ne vx vy]
  exact lt

theorem previous {i : ℕ} (possible : (pos x (i+1)).Nonempty) (above : base x ≤ i) :
    (pos x i).Nonempty := by
  let T := ((pos x (i+1)) ×ˢ Finset.univ).filter
    (fun p : Ranks P × P => p.1 p.2 < p.1 x ∧ ¬ p.2 < x)
  have ne : T.Nonempty := by
    obtain ⟨f,hf⟩ := possible
    have m : ¬ prior f x ⊆ lower x := by
      intro sub
      have l := Finset.card_le_card sub
      rw [card_prior,(mem_pos.mp hf).2] at l
      exact Nat.not_succ_le_self _ (l.trans above)
    obtain ⟨u,hu,nu⟩ := Finset.not_subset.mp m
    exact ⟨(f,u),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hf,Finset.mem_univ _⟩,(Finset.mem_filter.mp hu).2,
        fun l => nu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)⟩⟩
  obtain ⟨⟨f,u⟩,h,best⟩ := T.exists_max_image (fun p => (p.1 p.2).val) ne
  obtain ⟨pair,lt,no⟩ := Finset.mem_filter.mp h
  obtain ⟨mono,rank⟩ := mem_pos.mp (Finset.mem_product.mp pair).1
  change (f x).val = i+1 at rank
  change f u < f x at lt
  change ¬ u < x at no
  have step : (f u).val+1 = (f x).val := by
    by_contra ng
    have le : (f u).val+1 < (f x).val := by omega
    obtain ⟨v,hv⟩ := f.surjective ⟨(f u).val+1,le.trans (f x).isLt⟩
    have ev : (f v).val = (f u).val+1 := by rw [hv]
    have vb : f v < f x := Fin.lt_def.mpr (ev.trans_lt le)
    have vx : v ≠ x := fun e => vb.ne (congrArg f e)
    have ux : u ≠ x := fun e => lt.ne (congrArg f e)
    have below : v < x := by
      by_contra n
      have b := best (f,v) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp pair).1,Finset.mem_univ _⟩,vb,n⟩)
      change (f v).val ≤ (f u).val at b
      omega
    have ok := adjacent mono ev.symm (fun l => no (l.trans below))
    have rx : exchange u v f x = f x := by
      simp only [exchange,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ux.symm vx.symm]
    have ru : exchange u v f u = f v := by simp [exchange]
    have b := best (exchange u v f,u) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_pos.mpr ⟨ok,by rw [rx,rank]⟩,Finset.mem_univ _⟩,
        by change exchange u v f u < exchange u v f x; rw [ru,rx]; exact vb,no⟩)
    change (exchange u v f u).val ≤ (f u).val at b
    rw [ru] at b
    omega
  refine ⟨exchange u x f,mem_pos.mpr ⟨adjacent mono step no,?_⟩⟩
  simp only [exchange,Equiv.trans_apply,Equiv.swap_apply_right]
  omega

end Aigner.Tails
