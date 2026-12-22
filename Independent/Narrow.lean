module

public import Independent.Front
public import ApplyFirstPair
public import ApplyInduct

@[expose] public section

/-!
Aigner’s equality theorem and a sufficient condition for larger widths.
The ordered side of a
minimum forces the first three labels. The insertion law rules out a
positive mean run by producing three incomparable points, one of which
has at most one predecessor in the current summand.
The rest of the proof is induction on the remaining ordinal summand.
-/
namespace Aigner.Front
open Runs Factor Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

def Narrow (P : Type) [PartialOrder P] : Prop :=
  ∀ a b c : P, ¬ a ≤ b → ¬ b ≤ a → ¬ a ≤ c → ¬ c ≤ a → ¬ b ≤ c → ¬ c ≤ b → False

omit [Fintype P] in
lemma Narrow.subtype (h : Narrow P) (R : P → Prop) : Narrow (Subtype R) :=
  fun a b c => h a.val b.val c.val

omit [Fintype P] in
lemma Narrow.side (h : Narrow P) (m : BottomPoint y) : SideChain y := by
  intro u v yu yv
  have uy : ¬ u ≤ y := fun l => m u (lt_of_le_of_ne l (fun e => yu (le_of_eq e.symm)))
  have vy : ¬ v ≤ y := fun l => m v (lt_of_le_of_ne l (fun e => yv (le_of_eq e.symm)))
  exact or_iff_not_imp_left.mpr fun uv => by_contra fun vu => h y u v yu uy yv vy uv vu

lemma bottom_below (v : P) : ∃ u, u ≤ v ∧ BottomPoint u := by
  obtain ⟨f,hf⟩ := card_pos.mp (extensions_pos P)
  obtain ⟨u,hu,low⟩ := exists_min_image (univ.filter fun p => p ≤ v) f
    ⟨v,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have l := (mem_filter.mp hu).2
  exact ⟨u,l,fun w lt => ((mem_extensions.mp hf) lt).not_ge
    (low w (mem_filter.mpr ⟨mem_univ _,lt.le.trans l⟩))⟩

lemma pair_of_minima (ne : Nonempty P) (no : ¬ ∃ x : P, ∀ v, x ≤ v)
    (b : AtMost P (1/3)) :
    ∃ x y : P, BottomPoint x ∧ BottomPoint y ∧ x ≠ y ∧ prob P y x ≤ 1/3 := by
  obtain ⟨v⟩ := ne
  obtain ⟨x,_,mx⟩ := bottom_below v
  obtain ⟨u,nu⟩ := not_forall.mp (fun h => no ⟨x,h⟩)
  obtain ⟨y,hy,my⟩ := bottom_below u
  have xy : x ≠ y := fun e => nu (e ▸ hy)
  rcases min_le_iff.mp (b x y xy) with l|l
  · exact ⟨y,x,my,mx,xy.symm,l⟩
  · exact ⟨x,y,mx,my,xy,l⟩

omit [Fintype P] in
lemma minimal_separate {R : P → Prop} {u v : Subtype R}
    (ne : u ≠ v) (m : minimal v) : ¬ u ≤ v := fun l => m u (lt_of_le_of_ne l ne)

theorem split_of_narrow_remainder (o : Opening x y z) (e : EqualStarts x y z)
    (bound : AtMost P (1/3)) (n : Narrow (Rem x y z)) :
    ∀ v, rest x y z v → x < v ∧ y < v ∧ z < v := by
  rcases (t_pos x y z).eq_or_lt with h|p
  · exact splits o e h.symm
  obtain ⟨_,_,_,u,v,w,uv,uw,vw,hu,hv,hw⟩ := three_candidates o e bound p
  exact (n u v w (minimal_separate uv hv.1) (minimal_separate uv.symm hu.1)
    (minimal_separate uw hw.1) (minimal_separate uw.symm hu.1)
    (minimal_separate vw hw.1) (minimal_separate vw.symm hv.1)).elim

/-- In a final ordinal summand, each point of a three-element antichain
has two distinct predecessors in the same summand. -/
def TwoBelow (P : Type) [PartialOrder P] : Prop :=
  ∀ R : P → Prop, Cut R → ∀ a b c, R a → R b → R c →
    ¬ a ≤ b → ¬ b ≤ a → ¬ a ≤ c → ¬ c ≤ a → ¬ b ≤ c → ¬ c ≤ b →
    ∃ p q, R p ∧ R q ∧ p ≠ q ∧ p < a ∧ q < a

omit [Fintype P] in
lemma Narrow.twoBelow (h : Narrow P) : TwoBelow P := by
  intro _ _ a b c _ _ _ ab ba ac ca bc cb
  exact (h a b c ab ba ac ca bc cb).elim

omit [Fintype P] in
lemma TwoBelow.inherit {R : P → Prop} (d : TwoBelow P) (r : Cut R) :
    TwoBelow (Subtype R) := by
  intro S s a b c ha hb hc ab ba ac ca bc cb
  let T (u : P) := ∃ h : R u, S ⟨u,h⟩
  have cut : Cut T := by
    rintro u v nu ⟨hv,mv⟩
    by_cases h : R u
    · exact s ⟨u,h⟩ ⟨v,hv⟩ (fun w => nu ⟨h,w⟩) mv
    · exact r u v h hv
  obtain ⟨p,q,⟨hp,mp⟩,⟨hq,mq⟩,ne,lp,lq⟩ :=
    d T cut a b c ⟨a.property,ha⟩ ⟨b.property,hb⟩ ⟨c.property,hc⟩ ab ba ac ca bc cb
  exact ⟨⟨p,hp⟩,⟨q,hq⟩,mp,mq,fun e => ne (congrArg Subtype.val e),lp,lq⟩

omit [Fintype P] in
lemma TwoBelow.low (d : TwoBelow P) {a b c : P}
    (few : ∀ p q, p < a → q < a → p = q)
    (ab : ¬ a ≤ b) (ba : ¬ b ≤ a) (ac : ¬ a ≤ c) (ca : ¬ c ≤ a) :
    b ≤ c ∨ c ≤ b := by
  by_contra! h
  obtain ⟨p,q,_,_,ne,l,t⟩ :=
    d (fun _ => True) (fun _ _ nh _ => (nh trivial).elim)
      a b c trivial trivial trivial ab ba ac ca h.1 h.2
  exact ne (few p q l t)

omit [Fintype P] in
lemma TwoBelow.side (d : TwoBelow P) (m : BottomPoint y) : SideChain y := by
  intro u v yu yv
  have uy : ¬ u ≤ y := fun l => m u (lt_of_le_of_ne l (fun e => yu (le_of_eq e.symm)))
  have vy : ¬ v ≤ y := fun l => m v (lt_of_le_of_ne l (fun e => yv (le_of_eq e.symm)))
  exact d.low (fun p _ l _ => (m p l).elim) yu uy yv vy

lemma candidates_unique (o : Opening x y z) (e : EqualStarts x y z)
    (d : TwoBelow P) {c : P} (choice : c = z ∨ c = y)
    {u v : Rem x y z} (hu : candidate (rest x y z) c u)
    (hv : candidate (rest x y z) c v) : u = v := by
  have low : ∀ p, p < c → p = x := by
    rcases choice with rfl|rfl
    · exact zpred o e
    · exact fun p lp => (o.min₂ p lp).elim
  have nc (a : Rem x y z) : a.val ≠ c :=
    choice.elim (fun h => h.symm ▸ a.property.2.2) (fun h => h.symm ▸ a.property.2.1)
  have miss (a : Rem x y z) (ha : candidate (rest x y z) c a) : ¬ c ≤ a.val :=
    fun l => ha.2 (lt_of_le_of_ne l (nc a).symm)
  have above (a : Rem x y z) : ¬ a.val ≤ c :=
    fun l => a.property.1 (low a.val (lt_of_le_of_ne l (nc a)))
  have cmp := d.low (fun p q l t => (low p l).trans (low q t).symm)
    (miss u hu) (above u) (miss v hv) (above v)
  by_contra ne
  exact cmp.elim (minimal_separate ne hv.1) (minimal_separate (Ne.symm ne) hu.1)

theorem split_of_twoBelow (o : Opening x y z) (e : EqualStarts x y z)
    (b : AtMost P (1/3)) (d : TwoBelow P) :
    ∀ v, rest x y z v → x < v ∧ y < v ∧ z < v := by
  rcases (t_pos x y z).eq_or_lt with h|p
  · exact splits o e h.symm
  obtain ⟨c,_,ch,_,_,_,ne,_,_,hu,hv,_⟩ := three_candidates o e b p
  have choice : c = z ∨ c = y := ch.imp And.left And.left
  exact (ne (candidates_unique o e d choice hu hv)).elim

theorem first_three (ne : Nonempty P) (no : ¬ ∃ x : P, ∀ v, x ≤ v)
    (b : AtMost P (1/3)) (n : TwoBelow P) :
    ∃ x y z : P, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Shape [x,y,z] ∧ ∀ v, v ≠ x → v ≠ y → v ≠ z → x < v ∧ y < v ∧ z < v := by
  obtain ⟨x,y,mx,my,xy,p⟩ := pair_of_minima ne no b
  obtain ⟨z,o,e⟩ := opening mx my xy (n.side my) p b
  exact ⟨x,y,z,xy,o.xz.ne,o.yz,.inr ⟨x,y,z,rfl,o.xz,my x,mx y,
    fun h => xy (zpred o e y h).symm,my z⟩,
    fun v vx vy vz => split_of_twoBelow o e b n v ⟨vx,vy,vz⟩⟩

lemma first_block (n : TwoBelow P) (ne : Nonempty P) (b : AtMost P (1/3)) :
    ∃ B : List P, B ≠ [] ∧ B.Nodup ∧ Shape B ∧ Cut (Outside B) := by
  by_cases bottom : ∃ x : P, ∀ v, x ≤ v
  · obtain ⟨x,low⟩ := bottom
    refine ⟨[x],by simp,by simp,.inl ⟨x,rfl⟩,?_⟩
    intro u v nu hv
    simp [Outside] at nu hv
    subst u
    exact lt_of_le_of_ne (low v) (Ne.symm hv)
  obtain ⟨x,y,z,xy,xz,yz,shape,post⟩ := first_three ne bottom b n
  refine ⟨[x,y,z],by simp,by simp [xy,xz,yz],shape,?_⟩
  intro u v nu hv
  have hh : v ≠ x ∧ v ≠ y ∧ v ≠ z := by simpa [Outside] using hv
  obtain ⟨a,c,d⟩ := post v hh.1 hh.2.1 hh.2.2
  have hu : u = x ∨ u = y ∨ u = z := by simpa using (not_not.mp nu : u ∈ [x,y,z])
  rcases hu with rfl|rfl|rfl <;> assumption

theorem decompose (narrow : TwoBelow P) (b : AtMost P (1/3)) : Decomposes P := by
  suffices ∀ n : ℕ, ∀ (T : Type) [Fintype T] [PartialOrder T],
      Fintype.card T ≤ n → TwoBelow T → AtMost T (1/3) → Decomposes T from this _ P le_rfl narrow b
  intro n
  induction n with
  | zero =>
    intro T _ _ le _ _
    have emp := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card T = 0)
    exact ⟨[],by simp,fun x => isEmptyElim x,by simp,by simp⟩
  | succ n ih =>
    intro T _ _ le h bound
    rcases isEmpty_or_nonempty T with emp|ne
    · exact ⟨[],by simp,fun x => isEmptyElim x,by simp,by simp⟩
    obtain ⟨B,hn,nd,shape,cut⟩ := first_block h ne bound
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil B hn
    have lt : Fintype.card (top (Outside B)) < Fintype.card T :=
      Fintype.card_subtype_lt (p:=Outside B) (x:=x) (fun h => h hx)
    exact prepend nd shape cut (ih _ (by omega) (h.inherit cut) (cut.inherit bound))

theorem classify (n : TwoBelow P) (nc : ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a) :
    (AtMost P (1/3) ↔ HasBalance P (1/3)) ∧ (HasBalance P (1/3) ↔ Decomposes P) := by
  have le : HasBalance P (1/3) → AtMost P (1/3) :=
    fun h x y ne => h.2 ⟨x,y,ne,rfl⟩
  exact ⟨⟨fun b => (decompose n b).balance nc,le⟩,
    ⟨fun h => decompose n (le h),fun d => d.balance nc⟩⟩

end Aigner.Front
