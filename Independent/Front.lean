module

public import PreprintProofs.Aigner.Support
public import PreprintProofs.Aigner.Blocks

@[expose] public section

/-!
For a minimal point y, let E(k) count the extensions in which k points
precede y, and C(k) those in which fewer than k precede it. The numbers
E(k) decrease weakly by an adjacent exchange. If the points incomparable
to y form a chain, each nontrivial C(k) counts a single comparison.
-/
namespace Aigner.Front
open Finset Tails
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {x y u : P}

def BottomPoint (y : P) := ∀ v, ¬ v < y
def SideChain (y : P) := ∀ u v, ¬ y ≤ u → ¬ y ≤ v → u ≤ v ∨ v ≤ u

def early (y : P) (k : ℕ) :=
  (extensions P).filter (fun f => (f y).val < k)

lemma counts (y : P) (k : ℕ) :
    (early y (k+1)).card = (early y k).card + (pos y k).card := by
  have dis : Disjoint (early y k) (pos y k) := by
    refine disjoint_left.mpr fun f hf hg => ?_
    exact ((mem_filter.mp hf).2).ne (mem_pos.mp hg).2
  rw [← card_union_of_disjoint dis]
  congr 1
  ext f
  simp only [early,pos,mem_union,mem_filter]
  constructor
  · rintro ⟨m,h⟩
    exact (lt_or_eq_of_le (Nat.le_of_lt_succ h)).imp (fun l => ⟨m,l⟩) (fun l => ⟨m,l⟩)
  · rintro (⟨m,h⟩|⟨m,h⟩) <;> exact ⟨m,by omega⟩

lemma fewer (m : BottomPoint y) (k : ℕ) : (pos y (k+1)).card ≤ (pos y k).card := by
  by_cases hk : k < Fintype.card P
  · let previous (f : Ranks P) := f.symm ⟨k,hk⟩
    have place (f : Ranks P) : (f (previous f)).val = k := by simp [previous]
    let move (f : Ranks P) := exchange (previous f) y f
    have old (f : Ranks P) : move f (previous f) = f y := by simp [move,exchange]
    apply card_le_card_of_injOn move
    · intro f hf
      obtain ⟨mono,hy⟩ := mem_pos.mp hf
      refine mem_pos.mpr ⟨adjacent mono (by rw [place,hy]) (m _),?_⟩
      simp [move,exchange,place]
    · intro f hf g hg e
      have q : f y = g y := Fin.ext ((mem_pos.mp hf).2.trans (mem_pos.mp hg).2.symm)
      have same : previous f = previous g := by
        apply (move g).injective
        rw [old g,← e,old f,q]
      unfold move at e
      rw [same] at e
      exact exchange_injective _ _ e
  · have none : pos y (k+1) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      have := (mem_pos.mp hf).2
      omega
    rw [none,card_empty]
    exact Nat.zero_le _

lemma nonincreasing (m : BottomPoint y) {i j : ℕ} (h : i ≤ j) :
    (pos y j).card ≤ (pos y i).card := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (fewer m k).trans ih

lemma late_exists {k : ℕ} (h : (early y k).card < (extensions P).card) :
    ∃ f ∈ extensions P, k ≤ (f y).val := by
  obtain ⟨f,hf,miss⟩ := not_subset.mp (mt card_le_card h.not_ge :
    ¬ extensions P ⊆ early y k)
  exact ⟨f,hf,le_of_not_gt (fun b => miss (mem_filter.mpr ⟨hf,b⟩))⟩

lemma fixed_place (chain : SideChain y) {f : Ranks P} (mono : StrictMono f)
    (lt : f u < f y) : (f u).val = base u := by
  have out : ¬ y ≤ u := fun h => lt.not_ge (mono.monotone h)
  apply le_antisymm _ (lower_rank mono u)
  rw [← card_prior]
  apply card_le_card
  intro v hv
  have b := (mem_filter.mp hv).2
  have nv : ¬ y ≤ v := fun h => (b.trans lt).not_ge (mono.monotone h)
  exact mem_filter.mpr ⟨mem_univ _,(chain v u nv out).elim
    (fun h => lt_of_le_of_ne h (fun e => b.ne (congrArg f e)))
    (fun h => (b.not_ge (mono.monotone h)).elim)⟩

lemma comparison (chain : SideChain y) (out : ¬ y ≤ u) :
    early y (base u + 1) = before y u := by
  ext f
  simp only [early,mem_filter,mem_extensions,mem_before]
  refine and_congr_right fun mono => ?_
  constructor
  · intro l
    by_contra n
    have lt := lt_of_le_of_ne (le_of_not_gt n)
      (fun e => out (le_of_eq (f.injective e.symm)))
    have eq := fixed_place chain mono lt
    have := Fin.lt_def.mp lt
    omega
  · intro lt
    apply Nat.lt_succ_of_le
    rw [← card_prior]
    apply card_le_card
    intro v hv
    have b := (mem_filter.mp hv).2
    have nv : ¬ y ≤ v := fun h => b.not_ge (mono.monotone h)
    exact mem_filter.mpr ⟨mem_univ _,(chain v u nv out).elim
      (fun h => lt_of_le_of_ne h (fun e => (b.trans lt).ne (congrArg f e)))
      (fun h => ((b.trans lt).not_ge (mono.monotone h)).elim)⟩

lemma comparison_at (chain : SideChain y) {f : Ranks P} (mono : StrictMono f)
    {k : ℕ} (hu : (f u).val = k) (lt : k < (f y).val) :
    early y (k+1) = before y u := by
  have l : f u < f y := Fin.lt_def.mpr (hu.trans_lt lt)
  have e := (fixed_place chain mono l).symm.trans hu
  rw [← e]
  exact comparison chain (fun h => l.not_ge (mono.monotone h))


lemma majority_count (ne : y ≠ u) (h : prob P u y ≤ 1/3) :
    2 * (extensions P).card ≤ 3 * (before y u).card := by
  have count : (before y u).card + (before u y).card = (extensions P).card := by
    have eq : before u y = (extensions P).filter (fun f => ¬ f y < f u) := by
      apply filter_congr
      intro f _
      exact ⟨fun l => l.not_gt,
        fun l => lt_of_le_of_ne (le_of_not_gt l) (f.injective.ne ne.symm)⟩
    rw [eq]
    exact card_filter_add_card_filter_not _
  have := at_most_third h
  omega

/-- Once the first two positions together have probability at most one
third, every later jump has size at most one sixth. The first jump across
the forbidden interval is then impossible. -/
theorem beyond_one_third (m : BottomPoint y) (chain : SideChain y)
    (b : AtMost P (1/3)) : (extensions P).card < 3 * (early y 2).card := by
  by_contra! h
  have positive := extensions_pos P
  have single : 6 * (pos y 1).card ≤ (extensions P).card := by
    have l : (pos y 1).card ≤ (pos y 0).card := fewer m 0
    rw [counts y 1,counts y 0] at h
    omega
  have all (j : ℕ) (hj : 2 ≤ j) : 3 * (early y j).card ≤ (extensions P).card := by
    induction j,hj using Nat.le_induction with
    | base => exact h
    | succ k hk ih =>
      have t := nonincreasing m (show 1 ≤ k by omega)
      have small : 3 * (early y (k+1)).card < 2 * (extensions P).card := by
        rw [counts]
        omega
      obtain ⟨f,hf,late⟩ := late_exists (y:=y) (k:=k+1) (by omega)
      obtain ⟨u,eu⟩ := f.surjective ⟨k,by omega⟩
      have ku : (f u).val = k := by rw [eu]
      have ne : y ≠ u := fun e => by rw [e] at late; omega
      have eq := comparison_at chain (mem_extensions.mp hf) ku late
      rw [eq] at small ⊢
      rcases min_le_iff.mp (b y u ne) with low|high
      · exact at_most_third low
      · exact (small.not_ge (majority_count ne high)).elim
  have far := all (Fintype.card P + 2) (by omega)
  obtain ⟨f,_,late⟩ := late_exists (y:=y) (k:=Fintype.card P+2) (by omega)
  omega

lemma at_zero (xy : x ≠ y) (p : prob P y x ≤ 1/3) :
    3 * (pos y 0).card ≤ (extensions P).card := by
  apply le_trans _ (at_most_third p)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro f hf
  obtain ⟨h,k⟩ := mem_pos.mp hf
  refine mem_before.mpr ⟨h,lt_of_le_of_ne ?_ (f.injective.ne xy.symm)⟩
  exact Fin.le_def.mpr (by omega)

/-- Identify x and z in an extension beginning with two points before y.
They form the first two points of the side chain. -/
theorem opening (mx : BottomPoint x) (my : BottomPoint y) (xy : x ≠ y)
    (chain : SideChain y) (p : prob P y x ≤ 1/3) (b : AtMost P (1/3)) :
    ∃ z, Opening x y z ∧ EqualStarts x y z := by
  have c := beyond_one_third my chain b
  have late : (early y 2).card < (extensions P).card := by
    have h := at_zero xy p
    have d : (pos y 1).card ≤ (pos y 0).card := fewer my 0
    have e : early y 0 = ∅ := by simp [early]
    rw [counts y 1,counts y 0,e,card_empty]
    have := extensions_pos P
    omega
  obtain ⟨f,hf,fy⟩ := late_exists late
  have mono := mem_extensions.mp hf
  obtain ⟨u,hu⟩ := f.surjective ⟨0,by omega⟩
  obtain ⟨z,hz⟩ := f.surjective ⟨1,by omega⟩
  have fu : (f u).val = 0 := by rw [hu]
  have fz : (f z).val = 1 := by rw [hz]
  have below (v : P) (h : (f v).val < 2) : ¬ y ≤ v :=
    fun l => (show f v < f y from Fin.lt_def.mpr (by omega)).not_ge (mono.monotone l)
  have nx : ¬ y ≤ x := fun h => mx y (lt_of_le_of_ne h xy.symm)
  have ux : u = x := by
    rcases chain u x (below u (by omega)) nx with l|l
    · exact l.eq_or_lt.resolve_right (mx u)
    · apply (l.eq_or_lt.resolve_right ?_).symm
      intro lt
      have := Fin.lt_def.mp (mono lt)
      omega
  subst u
  have nz := below z (by omega)
  have xz : x < z := by
    have l : f x < f z := by rw [Fin.lt_def]; omega
    exact lt_of_le_of_ne ((chain x z nx nz).resolve_right (fun h => l.not_ge (mono.monotone h)))
      (fun e => l.ne (congrArg f e))
  have yz : y ≠ z := fun e => nz (le_of_eq e)
  have other : ∀ v, v ≠ x → v ≠ y → v ≠ z → ∃ w, w ≠ x ∧ w < v := by
    intro v vx vy vz
    by_cases h : y ≤ v
    · exact ⟨y,xy.symm,lt_of_le_of_ne h vy.symm⟩
    refine ⟨z,xz.ne.symm,lt_of_le_of_ne ?_ vz.symm⟩
    rcases chain z v nz h with l|l
    · exact l
    have t := Fin.lt_def.mp (mono (lt_of_le_of_ne l vz))
    exact (vx (f.injective (Fin.ext (by omega)))).elim
  have o : Opening x y z := ⟨xy,xz,yz,mx,my,other⟩
  have d := comparison_at chain mono fz (show 1 < (f y).val by omega)
  rw [d] at c
  have q := (min_le_iff.mp (b y z yz)).resolve_left (fun h => c.not_ge (at_most_third h))
  exact ⟨z,o,o.equal_starts p q⟩

end
end Aigner.Front
