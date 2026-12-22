module

public import PreprintProofs.Aigner.Opening

@[expose] public section

/-! The converse direction of Theorem 1 by explicit permutations of the
three-point summand, without a gap theorem or early-prefix estimates. -/
namespace Aigner
open scoped Classical
variable (P : Type) [Fintype P] [PartialOrder P]

/-- Condition (3), including disjointness and the exact local order on F. -/
def Decomposes : Prop :=
  ∃ B : List (List P),
    B.flatten.Nodup ∧ (∀ x : P, x ∈ B.flatten) ∧
    B.Pairwise (fun i j => ∀ x ∈ i, ∀ y ∈ j, x < y) ∧
    ∀ b ∈ B, (∃ x : P, b = [x]) ∨
      ∃ x y z : P, b = [x,y,z] ∧ x < z ∧ ¬ x < y ∧ ¬ y < x ∧ ¬ y < z ∧ ¬ z < y


/-- Condition (1), stated as an upper bound on every minority probability. -/
def AtMost (d : ℚ) : Prop :=
  ∀ x y : P, x ≠ y → min (prob P x y) (prob P y x) ≤ d

variable {P} {a b x y z u v : P}

def Inside (x y z u : P) := u = x ∨ u = y ∨ u = z

structure Triple (x y z : P) : Prop where
  xy : x ≠ y
  xz : x < z
  yz : y ≠ z
  inner : ∀ a b, Inside x y z a → Inside x y z b → a < b → a = x ∧ b = z
  outer : ∀ v, ¬Inside x y z v →
    (∀ a, Inside x y z a → a < v) ∨ (∀ a, Inside x y z a → v < a)

def Earlier (l r : List P) := ∀ x ∈ l, ∀ y ∈ r, x < y

omit [Fintype P] in
lemma compare_blocks {B : List (List P)} (ord : B.Pairwise Earlier) {l r : List P}
    (hl : l ∈ B) (hr : r ∈ B) : l = r ∨ Earlier l r ∨ Earlier r l := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hl
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  rcases lt_trichotomy i j with ij | eq | ji
  · exact .inr (.inl (ord.rel_get_of_lt ij))
  · exact .inl (congrArg B.get eq)
  · exact .inr (.inr (ord.rel_get_of_lt ji))

omit [Fintype P] in
theorem Decomposes.triple (h : Decomposes P) (ab : ¬ a ≤ b) (ba : ¬ b ≤ a) :
    ∃ x y z : P, Triple x y z ∧ Inside x y z a ∧ Inside x y z b := by
  obtain ⟨B,_,covers,ord,blocks⟩ := h
  obtain ⟨l,hl,ha⟩ := List.mem_flatten.mp (covers a)
  obtain ⟨r,hr,hb⟩ := List.mem_flatten.mp (covers b)
  rcases compare_blocks ord hl hr with e | lt | gt
  · subst r
    rcases blocks l hl with ⟨x,eq⟩ | ⟨x,y,z,eq,xz,nxy,nyx,nyz,nzy⟩
    · subst l
      have ax := List.mem_singleton.mp ha
      have bx := List.mem_singleton.mp hb
      exact (ab (ax.trans bx.symm).le).elim
    subst l
    have mem (w : P) : w ∈ [x,y,z] ↔ Inside x y z w := by simp [Inside]
    have xy : x ≠ y := fun e => nyz (e ▸ xz)
    have yz : y ≠ z := fun e => nxy (e.symm ▸ xz)
    refine ⟨x,y,z,⟨xy,xz,yz,?_,?_⟩,(mem a).mp ha,(mem b).mp hb⟩
    · rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) lt <;>
        first | exact ⟨rfl,rfl⟩ | exact (lt_irrefl _ lt).elim | exact (nxy lt).elim |
          exact (nyx lt).elim | exact (nyz lt).elim | exact (nzy lt).elim | exact (xz.asymm lt).elim
    · intro v nv
      obtain ⟨t,ht,hv⟩ := List.mem_flatten.mp (covers v)
      rcases compare_blocks ord hl ht with e | lt | gt
      · exact (nv ((mem v).mp (e.symm ▸ hv))).elim
      · exact Or.inl fun w hw => lt _ ((mem w).mpr hw) v hv
      · exact Or.inr fun w hw => gt v hv _ ((mem w).mpr hw)
  · exact (ab (lt a ha b hb).le).elim
  · exact (ba (gt b hb a ha).le).elim

/-- Only the relative order of x and z restricts a permutation inside F. -/
theorem Triple.permute (t : Triple x y z) {f : Ranks P} (hf : StrictMono f)
    (e : Equiv.Perm P) (fix : ∀ v, ¬ Inside x y z v → e v = v)
    (lt : f (e x) < f (e z)) : StrictMono (e.trans f) := by
  have stay (a : P) (ha : Inside x y z a) : Inside x y z (e a) := by
    by_contra no
    have eq : e a = a := e.injective (fix _ no)
    exact no (eq.symm ▸ ha)
  intro u v uv
  change f (e u) < f (e v)
  by_cases hu : Inside x y z u
  · by_cases hv : Inside x y z v
    · obtain ⟨rfl,rfl⟩ := t.inner u v hu hv uv
      exact lt
    rw [fix _ hv]
    rcases t.outer _ hv with hi | lo
    · exact hf (hi _ (stay _ hu))
    · exact (uv.asymm (lo u hu)).elim
  rw [fix _ hu]
  by_cases hv : Inside x y z v
  · rcases t.outer _ hu with hi | lo
    · exact (uv.asymm (hi v hv)).elim
    · exact hf (lo _ (stay _ hv))
  rw [fix _ hv]
  exact hf uv

lemma Triple.flip₁ (t : Triple x y z) {f : Ranks P} (hf : StrictMono f)
    (h : f y < f z) : StrictMono (exchange x y f) := by
  apply t.permute hf
  · intro v nv
    exact Equiv.swap_apply_of_ne_of_ne (fun e => nv (.inl e)) (fun e => nv (.inr (.inl e)))
  · simpa only [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne t.xz.ne.symm t.yz.symm] using h

lemma Triple.flip₂ (t : Triple x y z) {f : Ranks P} (hf : StrictMono f)
    (h : f x < f y) : StrictMono (exchange y z f) := by
  apply t.permute hf
  · intro v nv
    exact Equiv.swap_apply_of_ne_of_ne (fun e => nv (.inr (.inl e))) (fun e => nv (.inr (.inr e)))
  · simpa only [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne t.xy t.xz.ne] using h

theorem Triple.counts (t : Triple x y z) :
    3*(before y x).card = (extensions P).card ∧
    3*(before z y).card = (extensions P).card := by
  have L : (middle x y z).image (exchange x y) = before y x := by
    ext f
    constructor
    · intro h
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨mono,xy,yz⟩ := mem_middle.mp hg
      exact mem_before.mpr ⟨t.flip₁ mono yz,by simpa [exchange] using xy⟩
    intro h
    obtain ⟨mono,yx⟩ := mem_before.mp h
    refine Finset.mem_image.mpr ⟨exchange x y f,mem_middle.mpr
      ⟨t.flip₁ mono (yx.trans (mono t.xz)),?_,?_⟩,exchange_twice _ _ _⟩
    · simpa [exchange] using yx
    · simpa only [exchange,Equiv.trans_apply,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne t.xz.ne.symm t.yz.symm] using mono t.xz
  have R : (middle x y z).image (exchange y z) = before z y := by
    ext f
    constructor
    · intro h
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨mono,xy,yz⟩ := mem_middle.mp hg
      exact mem_before.mpr ⟨t.flip₂ mono xy,by simpa [exchange] using yz⟩
    intro h
    obtain ⟨mono,zy⟩ := mem_before.mp h
    refine Finset.mem_image.mpr ⟨exchange y z f,mem_middle.mpr
      ⟨t.flip₂ mono ((mono t.xz).trans zy),?_,?_⟩,exchange_twice _ _ _⟩
    · simpa only [exchange,Equiv.trans_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne t.xy t.xz.ne] using mono t.xz
    · simpa [exchange] using zy
  have hl := Finset.card_image_of_injective (middle x y z) (exchange_injective x y)
  have hr := Finset.card_image_of_injective (middle x y z) (exchange_injective y z)
  rw [L] at hl
  rw [R] at hr
  have := start_partition t.xy t.xz t.yz
  omega

theorem prob_sum (ne : a ≠ b) : prob P a b + prob P b a = 1 := by
  have eq : before b a = (extensions P).filter (fun f => ¬ f a < f b) := by
    apply Finset.filter_congr
    intro f _
    exact ⟨fun h => h.not_gt,fun h => lt_of_le_of_ne (le_of_not_gt h) (f.injective.ne ne.symm)⟩
  have ht : (before a b).card + (before b a).card = (extensions P).card := by
    rw [eq]
    exact Finset.card_filter_add_card_filter_not _
  have hp : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  change ((before a b).card:ℚ)/_ + ((before b a).card:ℚ)/_ = 1
  rw [← add_div,← Nat.cast_add,ht,div_self hp.ne']

lemma prob_reverse (h : a ≤ b) : prob P b a = 0 := by
  have emp : before b a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨mono,lt⟩ := mem_before.mp hf
    exact lt.not_ge (mono.monotone h)
  change ((before b a).card:ℚ)/(extensions P).card = 0
  rw [emp]
  simp

theorem minority (h : prob P a b = 1/3) (ne : a ≠ b) :
    min (prob P a b) (prob P b a) = 1/3 := by
  have sum := prob_sum ne
  rw [min_eq_left (by linarith only [h,sum] : prob P a b ≤ prob P b a)]
  exact h

theorem Decomposes.incomparable (h : Decomposes P) (ab : ¬ a ≤ b) (ba : ¬ b ≤ a) :
    min (prob P a b) (prob P b a) = 1/3 := by
  obtain ⟨x,y,z,t,ha,hb⟩ := h.triple ab ba
  have left := minority (a:=y) (b:=x) (third_prob (s:=before y x) t.counts.1) t.xy.symm
  have right := minority (a:=z) (b:=y) (third_prob (s:=before z y) t.counts.2) t.yz.symm
  have xz := t.xz.le
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (ab le_rfl).elim | exact (ab xz).elim | exact (ba xz).elim |
      exact left | exact right | exact (min_comm _ _).trans left | exact (min_comm _ _).trans right

/-- (3) implies (2), independently of the external classification. -/
theorem Decomposes.balance (h : Decomposes P) (nc : ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a) :
    HasBalance P (1/3) := by
  constructor
  · obtain ⟨a,b,ab,ba⟩ := nc
    exact ⟨a,b,fun e => ab e.le,(h.incomparable ab ba).symm⟩
  · rintro _ ⟨a,b,_,rfl⟩
    by_cases ab : a ≤ b
    · exact (min_le_right _ _).trans ((prob_reverse ab).trans_le (by norm_num))
    by_cases ba : b ≤ a
    · exact (min_le_left _ _).trans ((prob_reverse ba).trans_le (by norm_num))
    exact (h.incomparable ab ba).le

end Aigner
