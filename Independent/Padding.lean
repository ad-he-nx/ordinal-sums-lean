module

public import ApplyGlobal
public import Independent.Majority
public import Mathlib.Order.WithBot

@[expose] public section

/-!
Padding by an upper chain. Inserting a largest point preserves each
comparison between old points, since the added point must come last.
Repeat the construction until there are at least ten places.
-/
namespace Aigner.Padding
open Factor Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P]

local instance : Fintype (WithTop P) := inferInstanceAs (Fintype (Option P))

omit [PartialOrder P] in
lemma card : Fintype.card (WithTop P) = Fintype.card P + 1 := Fintype.card_option

def key (f : Ranks P) (u : WithTop P) : ℕ :=
  WithTop.recTopCoe (Fintype.card P) (fun v => (f v).val) u

omit [PartialOrder P] in
lemma key_inj (f : Ranks P) : Function.Injective (key f) := by
  intro u v
  induction u using WithTop.recTopCoe <;> induction v using WithTop.recTopCoe
  · intro; rfl
  · exact fun h => ((f _).isLt.ne h.symm).elim
  · exact fun h => ((f _).isLt.ne h).elim
  · intro e; exact congrArg WithTop.some (f.injective (Fin.ext e))

def extend (f : Ranks P) := sortRank (key f) (key_inj f)
def drop (f : Ranks (WithTop P)) := sortRank (fun v : P => (f v).val)
  (fun _ _ h => WithTop.coe_injective (f.injective (Fin.ext h)))

omit [PartialOrder P] in
lemma ext_lt (f : Ranks P) (u v : P) :
    extend f (u : WithTop P) < extend f v ↔ f u < f v := sorted _ _ _ _

omit [PartialOrder P] in
lemma ext_top (f : Ranks P) (u : P) : extend f (u : WithTop P) < extend f ⊤ :=
  (sorted _ _ _ _).mpr (f u).isLt

omit [PartialOrder P] in
lemma drop_lt (f : Ranks (WithTop P)) (u v : P) :
    drop f u < drop f v ↔ f (u : WithTop P) < f v := sorted _ _ _ _

omit [PartialOrder P] in
lemma drop_ext (f : Ranks P) : drop (extend f) = f :=
  by_order _ _ (fun u v => (drop_lt _ u v).trans (ext_lt _ u v))

lemma ext_drop {f : Ranks (WithTop P)} (m : f ∈ extensions (WithTop P)) :
    extend (drop f) = f := by
  apply by_order
  have high (u : P) := mem_extensions.mp m (WithTop.coe_lt_top u)
  intro u v
  induction u using WithTop.recTopCoe <;> induction v using WithTop.recTopCoe
  · simp
  · exact iff_of_false (ext_top _ _).not_gt (high _).not_gt
  · exact iff_of_true (ext_top _ _) (high _)
  · exact (ext_lt _ _ _).trans (drop_lt _ _ _)

lemma ext_mem {f : Ranks P} (m : f ∈ extensions P) : extend f ∈ extensions (WithTop P) := by
  apply mem_extensions.mpr
  intro u v
  induction u using WithTop.recTopCoe <;> induction v using WithTop.recTopCoe
  · simp
  · exact fun lt => (not_top_lt lt).elim
  · exact fun _ => ext_top _ _
  · exact fun lt => (ext_lt _ _ _).mpr (mem_extensions.mp m (WithTop.coe_lt_coe.mp lt))

lemma drop_mem {f : Ranks (WithTop P)} (m : f ∈ extensions (WithTop P)) :
    drop f ∈ extensions P :=
  mem_extensions.mpr fun _ _ lt =>
    (drop_lt _ _ _).mpr (mem_extensions.mp m (WithTop.coe_lt_coe.mpr lt))

lemma all_ext (P : Type) [Fintype P] [PartialOrder P] :
    extensions (WithTop P) = (extensions P).image extend := by
  ext f
  constructor
  · exact fun h => mem_image.mpr ⟨_,drop_mem h,ext_drop h⟩
  · intro h
    obtain ⟨g,m,rfl⟩ := mem_image.mp h
    exact ext_mem m

omit [PartialOrder P] in
lemma ext_inj : Function.Injective (extend (P:=P)) :=
  Function.LeftInverse.injective drop_ext

theorem same (u v : P) : prob (WithTop P) u v = prob P u v := by
  rw [prob,prob,all_ext,filter_image,card_image_of_injective _ ext_inj,
    card_image_of_injective _ ext_inj]
  simp only [ext_lt]

lemma weak (b : AtMost P (1/3)) : AtMost (WithTop P) (1/3) := by
  intro u v
  induction u using WithTop.recTopCoe <;> induction v using WithTop.recTopCoe
  · simp
  · intro _
    exact (min_le_left _ _).trans ((prob_reverse le_top).trans_le (by norm_num))
  · intro _
    exact (min_le_right _ _).trans ((prob_reverse le_top).trans_le (by norm_num))
  · intro ne
    rw [same,same]
    exact b _ _ (fun e => ne (congrArg WithTop.some e))

omit [Fintype P] in
lemma no_bottom (ne : Nonempty P) (h : ¬ ∃ x : P, ∀ v, x ≤ v) :
    ¬ ∃ x : WithTop P, ∀ v, x ≤ v := by
  rintro ⟨x,hx⟩
  induction x using WithTop.recTopCoe with
  | top =>
    obtain ⟨v⟩ := ne
    exact (WithTop.coe_lt_top v).not_ge (hx _)
  | coe x => exact h ⟨x,fun v => WithTop.coe_le_coe.mp (hx _)⟩

theorem pad (n : ℕ) (ne : Nonempty P) (b : AtMost P (1/3))
    (no : ¬ ∃ x : P, ∀ v, x ≤ v) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : PartialOrder Q) (f : P → Q),
      Function.Injective f ∧ (∀ u v, f u < f v ↔ u < v) ∧
      (∀ w, (¬ ∃ v, f v = w) → ∀ u, f u < w) ∧
      AtMost Q (1/3) ∧ (¬ ∃ x : Q, ∀ v, x ≤ v) ∧
      n ≤ Fintype.card Q ∧ ∃ t : Q, ∀ u, u ≤ t := by
  induction n with
  | zero =>
    refine ⟨WithTop P,inferInstance,inferInstance,WithTop.some,WithTop.coe_injective,
      fun _ _ => WithTop.coe_lt_coe,?_,weak b,no_bottom ne no,Nat.zero_le _,⊤,fun _ => le_top⟩
    intro w
    induction w using WithTop.recTopCoe with
    | top => exact fun _ v => WithTop.coe_lt_top v
    | coe w => exact fun h => (h ⟨w,rfl⟩).elim
  | succ n ih =>
    obtain ⟨Q,fi,po,f,inj,ord,high,bq,nq,len,t,_⟩ := ih
    refine ⟨WithTop Q,inferInstance,inferInstance,fun u => (f u : WithTop Q),
      WithTop.coe_injective.comp inj,fun _ _ => WithTop.coe_lt_coe.trans (ord _ _),
      ?_,weak bq,no_bottom ⟨t⟩ nq,by rw [card]; omega,⊤,fun _ => le_top⟩
    intro w
    induction w using WithTop.recTopCoe with
    | top => exact fun _ v => WithTop.coe_lt_top (f v)
    | coe w =>
      intro h v
      refine WithTop.coe_lt_coe.mpr (high w ?_ v)
      rintro ⟨u,rfl⟩
      exact h ⟨u,rfl⟩

end
end Aigner.Padding
