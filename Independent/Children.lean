module

public import Independent.Majority
public import ApplyLate

@[expose] public section

/-! The first two points in the majority order are assumed to be the
only minima. We prove that a point with sole strict predecessor x exists.
If there is at most one, it must be third in the majority order. -/
namespace Aigner.Majority
open Finset Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

def child (x z : P) := ∀ w, w < z ↔ w = x

def minima (x y : P) :=
  ∀ v, (∀ w, ¬ w < v) ↔ v = x ∨ v = y

lemma away (p : wins x y) (m : minima x y) :
    ∃ v, v ≠ x ∧ v ≠ y ∧ ¬ y < v := by
  by_contra! h
  have mx := (m x).mpr (.inl rfl)
  have my := (m y).mpr (.inr rfl)
  have le : (before x y).card ≤ (before y x).card := by
    apply card_le_card_of_injOn (exchange x y) _ (exchange_injective x y).injOn
    intro f hf
    obtain ⟨mono,xy⟩ := mem_before.mp hf
    refine mem_before.mpr ⟨?_,by simpa [exchange] using xy⟩
    intro u v lt
    have vx : v ≠ x := fun e => mx u (e ▸ lt)
    have vy : v ≠ y := fun e => my u (e ▸ lt)
    have last := mono (h v vx vy)
    simp only [exchange,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne vx vy]
    by_cases ux : u = x
    · simpa only [ux,Equiv.swap_apply_left] using last
    by_cases uy : u = y
    · simpa only [uy,Equiv.swap_apply_right] using xy.trans last
    rw [Equiv.swap_apply_of_ne_of_ne ux uy]
    exact mono lt
  have q : prob P x y ≤ prob P y x :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (Nat.cast_nonneg _)
  linarith only [q,p.2,prob_sum p.1]

theorem child_exists (p : wins x y) (m : minima x y) : ∃ z, child x z := by
  obtain ⟨v,vx,vy,ny⟩ := away p m
  obtain ⟨f,hf⟩ := card_pos.mp (extensions_pos P)
  let A := univ.filter (fun u => u ≠ x ∧ u ≠ y ∧ ¬ y < u)
  obtain ⟨z,hz,low⟩ := exists_min_image A f
    ⟨v,mem_filter.mpr ⟨mem_univ _,vx,vy,ny⟩⟩
  obtain ⟨zx,zy,out⟩ := (mem_filter.mp hz).2
  have base (w : P) (lt : w < z) : w = x := by
    by_contra ne
    have wy : w ≠ y := fun e => out (e ▸ lt)
    have hw : w ∈ A :=
      mem_filter.mpr ⟨mem_univ _,ne,wy,fun l => out (l.trans lt)⟩
    exact (mem_extensions.mp hf lt).not_ge (low w hw)
  have nz : ¬ ∀ w, ¬ w < z := fun a => ((m z).mp a).elim zx zy
  push Not at nz
  obtain ⟨w,lt⟩ := nz
  have xz : x < z := base w lt ▸ lt
  exact ⟨z,fun a => ⟨base a,fun e => e.symm ▸ xz⟩⟩

lemma opening_index (b : AtMost P (1/3)) (ix : index x = 1) (iy : index y = 2)
    (o : Opening x y z) (e : EqualStarts x y z) : index z = 3 := by
  have below (v : P) (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z) : index z < index v := by
    have hp := cmp_late o e ⟨v,vx,vy,vz⟩ z
    rw [(delay_prob o e).2] at hp
    have cap : Rank.exceptional (t x y z) ≤ 1/3 := by
      unfold Rank.exceptional
      apply (div_le_iff₀ (by linarith [t_pos x y z] : 0 < 3+3*t x y z)).mpr
      linarith [t_le_one o e]
    exact less b ⟨vz.symm,hp.trans cap⟩
  have px : index z ≠ index x := (distinct b).ne o.xz.ne.symm
  have py : index z ≠ index y := (distinct b).ne o.yz.symm
  have pos : 1 ≤ index z := Nat.succ_pos _
  have bound := bounded z
  obtain ⟨v,hv⟩ := (ranking b).surjective ⟨2,by omega⟩
  have rankv : index v = 3 := by rw [← label b v,hv]
  by_contra no
  have l := below v (fun a => by rw [a,ix] at rankv; omega)
    (fun a => by rw [a,iy] at rankv; omega) (fun a => no (a ▸ rankv))
  omega

theorem single_child (b : AtMost P (1/3)) (ix : index x = 1) (iy : index y = 2)
    (m : minima x y) (unique : ∀ u v, child x u → child x v → u = v) :
    ∃ z, index z = 3 ∧ Opening x y z ∧ EqualStarts x y z := by
  have xy : x ≠ y := fun h => by rw [h] at ix; omega
  have p := inversion b (show index x < index y by omega)
  obtain ⟨z,hz⟩ := child_exists ⟨xy,p⟩ m
  have xz := (hz x).mpr rfl
  have yz : y ≠ z := fun e => (m y).mpr (.inr rfl) x (e.symm ▸ xz)
  have o : Opening x y z := by
    refine ⟨xy,xz,yz,(m x).mpr (.inl rfl),(m y).mpr (.inr rfl),?_⟩
    intro v vx vy vz
    by_contra! bad
    have below (w : P) (lt : w < v) : w = x := by_contra (fun ne => bad w ne lt)
    have nz : ¬ ∀ w, ¬ w < v := fun h => ((m v).mp h).elim vx vy
    push Not at nz
    obtain ⟨w,l⟩ := nz
    have xv : x < v := below w l ▸ l
    exact vz (unique v z (fun a => ⟨below a,fun e => e.symm ▸ xv⟩) hz)
  have q : index y < index z := by
    have l := less b (order_wins xz)
    have k := (distinct b).ne yz
    omega
  have e := o.equal_starts p (inversion b q)
  exact ⟨z,opening_index b ix iy o e,o,e⟩

end Aigner.Majority

