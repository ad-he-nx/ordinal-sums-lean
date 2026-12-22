module

public import Balance.Theorem

@[expose] public section

/-!
A coordinate description of the extensions of a union of two chains.
For a point on A its coordinate is the number of points of the other
chain that occur before it. The coordinate may be prescribed between
two realizable values, subject only to monotonicity on A.
-/
namespace Neighbor
open Balance Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
  {A : Finset α} {x y : α} {l m : List α}

theorem mem (hl : l ∈ Ext univ) (x : α) : x ∈ l := (ext_elements hl x).mpr (mem_univ _)

theorem inj (hl : l ∈ Ext univ) : Function.Injective l.idxOf :=
  fun x _ h => (List.idxOf_inj (mem hl x)).mp h

theorem respects (hl : l ∈ Ext univ) {a b : α} (e : a < b) : l.idxOf a < l.idxOf b :=
  lt_of_le_of_ne (one_order e.le hl) ((inj hl).ne e.ne)

theorem list_eq (hl : l ∈ Ext univ) (hm : m ∈ Ext univ)
    (e : ∀ a b, l.idxOf a < l.idxOf b → m.idxOf a < m.idxOf b) : l = m := by
  have dl := (mem_ext.mp hl).1.nodup
  have dm := (mem_ext.mp hm).1.nodup
  apply List.Perm.eq_of_pairwise (le := fun a b => m.idxOf a < m.idxOf b)
      (fun a b _ _ h g => (h.asymm g).elim)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    apply e
    rwa [dl.idxOf_getElem,dl.idxOf_getElem]
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rwa [dm.idxOf_getElem,dm.idxOf_getElem]
  · exact (List.perm_ext_iff_of_nodup dl dm).mpr fun a => iff_of_true (mem hl a) (mem hm a)

def slot (A : Finset α) (l : List α) (a : α) : ℤ :=
  (l.idxOf a : ℤ) + 1 - (chainIndex A a : ℤ)

theorem coordinate (ch : Two A) (hl : l ∈ Ext univ) (hx : x ∈ A) :
    0 ≤ slot A l x ∧ slot A l x ≤ (Aᶜ.card : ℤ) ∧
    ∀ y ∈ Aᶜ, (l.idxOf x < l.idxOf y ↔ slot A l x < chainIndex Aᶜ y) := by
  have h := List.idxOf_lt_length_of_mem (mem hl x)
  rw [ext_size hl,card_univ] at h
  obtain ⟨c,d⟩ := mem_levels.mp (level_stage h.le hl)
  obtain ⟨c',d'⟩ := mem_levels.mp (level_stage (k:=l.idxOf x+1) h hl)
  have a := (mem_stage_iff hl x (l.idxOf x)).symm.trans (ch.first.rank_iff d hx)
  have a' := (mem_stage_iff hl x (l.idxOf x+1)).symm.trans (ch.first.rank_iff d' hx)
  have sub : stage ∅ (l.idxOf x) l ⊆ stage ∅ (l.idxOf x+1) l := by
    intro u hu
    exact (mem_stage_iff hl u _).mpr (by have := (mem_stage_iff hl u _).mp hu;omega)
  have t := rnk_step A sub (c'.trans (congrArg (· + 1) c.symm))
  have s := rnk_add A (stage ∅ (l.idxOf x+1) l)
  have b : rnk Aᶜ (stage ∅ (l.idxOf x+1) l) ≤ Aᶜ.card :=
    card_le_card inter_subset_right
  unfold slot
  refine ⟨by omega,by omega,?_⟩
  intro y hy
  have yb := (mem_stage_iff hl y (l.idxOf x+1)).symm.trans (ch.second.rank_iff d' hy)
  omega

omit [DecidableEq α] [Fintype α] in
theorem chain_strict {a b : α} (ha : b ∈ A) (ab : a < b) :
    chainIndex A a < chainIndex A b := by
  apply card_lt_card
  constructor
  · intro t h
    obtain ⟨m,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,l.trans ab.le⟩
  · intro s
    exact ab.not_ge (mem_filter.mp (s (mem_filter.mpr ⟨by assumption,le_rfl⟩))).2

omit [Fintype α] in
theorem chain_range (C : InChain A) (k : ℕ) (hk : k < A.card) :
    ∃ b ∈ A, chainIndex A b = k+1 := by
  let f := fun b => chainIndex A b - 1
  have ih : Set.InjOn f ↑A := by
    intro x hx y hy e
    unfold f at e
    by_contra ne
    have := index_bounds hx
    have := index_bounds hy
    rcases C hx hy with l|l
    · have := chain_strict hy (lt_of_le_of_ne l ne);omega
    · have := chain_strict hx (lt_of_le_of_ne l (Ne.symm ne));omega
  have eq : A.image f = range A.card := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (by unfold f;have := index_bounds hb;omega)
    rw [card_range,card_image_of_injOn ih]
  obtain ⟨b,hb,be⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr hk : k ∈ A.image f)
  unfold f at be
  exact ⟨b,hb,by have := index_bounds hb;omega⟩

theorem slot_mono (ch : Two A) (hl : l ∈ Ext univ) :
    ∀ a ∈ A, ∀ b ∈ A, a ≤ b → slot A l a ≤ slot A l b := by
  intro a ha b hb ab
  obtain ⟨_,u,f⟩ := coordinate ch hl ha
  obtain ⟨v,_,g⟩ := coordinate ch hl hb
  by_contra! h
  obtain ⟨z,hz,zi⟩ := chain_range ch.second (slot A l b).toNat (by omega)
  have zl := one_order ab hl
  have := (f z hz).mp (zl.trans_lt ((g z hz).mpr (by omega)))
  omega

theorem unique (ch : Two A) (hl : l ∈ Ext univ) (hm : m ∈ Ext univ)
    (eq : ∀ a ∈ A, slot A l a = slot A m a) : l = m := by
  apply list_eq hl hm
  intro a b h
  have same {B : Finset α} (c : InChain B) (ha : a ∈ B) (hb : b ∈ B) :
      m.idxOf a < m.idxOf b :=
    respects hm (lt_of_le_of_ne ((c ha hb).resolve_right (fun v => h.not_ge (one_order v hl)))
      (fun t => h.ne (congrArg l.idxOf t)))
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · exact same ch.first ha hb
  · rw [(coordinate ch hm ha).2.2 _ (mem_compl.mpr hb),←eq a ha]
    exact (coordinate ch hl ha).2.2 _ (mem_compl.mpr hb) |>.mp h
  · by_contra! bad
    have lt := lt_of_le_of_ne bad (fun t => h.ne (congrArg l.idxOf ((inj hm t).symm)))
    apply h.asymm
    rwa [(coordinate ch hl hb).2.2 _ (mem_compl.mpr ha),eq b hb,
      ←(coordinate ch hm hb).2.2 _ (mem_compl.mpr ha)]
  exact same ch.second (mem_compl.mpr ha) (mem_compl.mpr hb)

/-- A key, with the original extension used only to break ties. -/
theorem arrange (hl : l ∈ Ext univ) (key : α → ℤ)
    (mono : ∀ a b, a < b → key a ≤ key b) :
    ∃ r ∈ Ext univ, ∀ a b, key a < key b → r.idxOf a < r.idxOf b := by
  let R a b := key a < key b ∨ (key a = key b ∧ l.idxOf a ≤ l.idxOf b)
  let _ : IsTrans α R := ⟨by intro a b c;unfold R;omega⟩
  let _ : Std.Antisymm R := ⟨by intro a b;unfold R;intro p q;apply inj hl;change l.idxOf a = l.idxOf b;omega⟩
  let _ : Std.Total R := ⟨by intro a b;unfold R;omega⟩
  let r := univ.sort R
  have p : r.Pairwise R := pairwise_sort _ _
  have d : r.Nodup := sort_nodup _ _
  have hr : r ∈ Ext univ := by
    refine mem_ext.mpr ⟨List.Pairwise.imp₂ ?_ p d,sort_toFinset _ _⟩
    intro a b e ne h
    have lt := lt_of_le_of_ne h (Ne.symm ne)
    have := mono _ _ lt
    have := respects hl lt
    unfold R at e
    omega
  refine ⟨r,hr,?_⟩
  intro a b ab
  by_contra! h
  have lt := lt_of_le_of_ne h (fun t => ab.ne (congrArg key ((inj hr t).symm)))
  have u := List.pairwise_iff_getElem.mp p _ _
    (List.idxOf_lt_length_of_mem (mem hr b)) (List.idxOf_lt_length_of_mem (mem hr a)) lt
  rw [List.getElem_idxOf,List.getElem_idxOf] at u
  unfold R at u
  omega

theorem realize (ch : Two A) (hl : l ∈ Ext univ) (hm : m ∈ Ext univ) (v : α → ℤ)
    (between : ∀ a ∈ A, (slot A l a ≤ v a ∧ v a ≤ slot A m a) ∨
      (slot A m a ≤ v a ∧ v a ≤ slot A l a))
    (mon : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → v a ≤ v b) :
    ∃ r ∈ Ext univ, ∀ a ∈ A, slot A r a = v a := by
  let key := fun a => if a ∈ A then 2*v a + 1 else 2*(chainIndex Aᶜ a : ℤ)
  have ok : ∀ a b, a < b → key a ≤ key b := by
    intro a b ab
    dsimp only [key]
    split <;> rename_i ha <;> split <;> rename_i hb
    · have := mon a ha b hb ab.le;omega
    · have s := ((coordinate ch hl ha).2.2 _ (mem_compl.mpr hb)).mp (respects hl ab)
      have t := ((coordinate ch hm ha).2.2 _ (mem_compl.mpr hb)).mp (respects hm ab)
      have := between a ha;omega
    · have s := mt ((coordinate ch hl hb).2.2 _ (mem_compl.mpr ha)).mpr
        (respects hl ab).asymm
      have t := mt ((coordinate ch hm hb).2.2 _ (mem_compl.mpr ha)).mpr
        (respects hm ab).asymm
      have := between b hb;omega
    · have := chain_strict (mem_compl.mpr hb) ab;omega
  obtain ⟨r,hr,rk⟩ := arrange hl key ok
  refine ⟨r,hr,?_⟩
  intro a ha
  have h := between a ha
  obtain ⟨u,u',_⟩ := coordinate ch hl ha
  obtain ⟨w,w',_⟩ := coordinate ch hm ha
  obtain ⟨q,q',f⟩ := coordinate ch hr ha
  rcases lt_trichotomy (slot A r a) (v a) with less|e|more
  · obtain ⟨z,hz,zi⟩ := chain_range ch.second (slot A r a).toNat (by omega)
    have kz : key z < key a := by dsimp only [key];rw [ite_eq_left ha,ite_eq_right (mem_compl.mp hz)];omega
    exact ((rk z a kz).asymm ((f z hz).mpr (by omega))).elim
  · exact e
  · obtain ⟨z,hz,zi⟩ := chain_range ch.second (v a).toNat (by omega)
    have kz : key a < key z := by dsimp only [key];rw [ite_eq_left ha,ite_eq_right (mem_compl.mp hz)];omega
    have := (f z hz).mp (rk a z kz)
    omega

end
end Neighbor

