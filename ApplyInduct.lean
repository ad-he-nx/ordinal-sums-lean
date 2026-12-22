module

public import ApplyFactor

@[expose] public section

/-! The last induction of the score proof. The first block is
removed, the comparison probabilities on the complement are unchanged
and its block list is lifted back to the original order. -/
namespace Aigner.Factor
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P]

def Shape (b : List P) := (∃ x : P, b = [x]) ∨
  ∃ x y z : P, b = [x,y,z] ∧ x < z ∧ ¬ x < y ∧ ¬ y < x ∧ ¬ y < z ∧ ¬ z < y

def Outside (b : List P) (x : P) := x ∉ b

omit [Fintype P] in
lemma prepend {b : List P} (nd : b.Nodup) (shape : Shape b)
    (cut : Cut (Outside b)) (tail : Decomposes (top (Outside b))) :
    Decomposes P := by
  obtain ⟨B,hB,cover,ord,blocks⟩ := tail
  let v : top (Outside b) → P := Subtype.val
  refine ⟨b :: B.map (List.map v),?_,?_,?_,?_⟩
  · rw [List.flatten_cons,← List.map_flatten,List.nodup_append]
    refine ⟨nd,hB.map Subtype.val_injective,?_⟩
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
    exact fun e => u.property (show v u ∈ b from e ▸ hx)
  · intro x
    rw [List.flatten_cons,← List.map_flatten,List.mem_append]
    by_cases h : x ∈ b
    · exact .inl h
    · exact .inr (List.mem_map.mpr ⟨⟨x,h⟩,cover _,rfl⟩)
  · rw [List.pairwise_cons,List.pairwise_map]
    constructor
    · intro l hl x hx y hy
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hl
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      exact cut x u.val (fun q => q hx) u.property
    · apply ord.imp
      intro i j h x hx y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
      exact h u hu w hw
  · intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact shape
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hl
    rcases blocks w hw with ⟨u,rfl⟩|⟨i,j,k,rfl,lt,xy,yx,yz,zy⟩
    · exact .inl ⟨u.val,rfl⟩
    · exact .inr ⟨i.val,j.val,k.val,rfl,lt,xy,yx,yz,zy⟩

/-- Only the case of a nonempty order without a bottom point needs a
local theorem. It must supply a triple preceding the entire remainder. -/
def LocalSplit : Prop :=
  ∀ (T : Type) [Fintype T] [PartialOrder T], Nonempty T → AtMost T (1/3) →
    (¬ ∃ x : T, ∀ v, x ≤ v) → ∃ x y z : T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Shape [x,y,z] ∧ ∀ v, v ≠ x → v ≠ y → v ≠ z → x < v ∧ y < v ∧ z < v

lemma first_block (localStep : LocalSplit) (ne : Nonempty P) (b : AtMost P (1/3)) :
    ∃ B : List P, B ≠ [] ∧ B.Nodup ∧ Shape B ∧ Cut (Outside B) := by
  by_cases bottom : ∃ x : P, ∀ v, x ≤ v
  · obtain ⟨x,low⟩ := bottom
    refine ⟨[x],by simp,by simp,.inl ⟨x,rfl⟩,?_⟩
    intro u v nu hv
    simp [Outside] at nu hv
    subst u
    exact lt_of_le_of_ne (low v) (Ne.symm hv)
  obtain ⟨x,y,z,xy,xz,yz,shape,post⟩ := localStep P ne b bottom
  refine ⟨[x,y,z],by simp,by simp [xy,xz,yz],shape,?_⟩
  intro u v nu hv
  have hh : v ≠ x ∧ v ≠ y ∧ v ≠ z := by simpa [Outside] using hv
  obtain ⟨a,c,d⟩ := post v hh.1 hh.2.1 hh.2.2
  have hu : u = x ∨ u = y ∨ u = z := by simpa using (not_not.mp nu : u ∈ [x,y,z])
  rcases hu with rfl|rfl|rfl <;> assumption

theorem decompose (localStep : LocalSplit) (b : AtMost P (1/3)) : Decomposes P := by
  suffices ∀ n : ℕ, ∀ (T : Type) [Fintype T] [PartialOrder T],
      Fintype.card T ≤ n → AtMost T (1/3) → Decomposes T from this _ P le_rfl b
  intro n
  induction n with
  | zero =>
    intro T _ _ le _
    have emp := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card T = 0)
    exact ⟨[],by simp,fun x => isEmptyElim x,by simp,by simp⟩
  | succ n ih =>
    intro T _ _ le bound
    rcases isEmpty_or_nonempty T with emp|ne
    · exact ⟨[],by simp,fun x => isEmptyElim x,by simp,by simp⟩
    obtain ⟨B,hn,nd,shape,cut⟩ := first_block localStep ne bound
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil B hn
    have lt : Fintype.card (top (Outside B)) < Fintype.card T :=
      Fintype.card_subtype_lt (p:=Outside B) (x:=x) (fun h => h hx)
    exact prepend nd shape cut (ih _ (by omega) (cut.inherit bound))

theorem classify (localStep : LocalSplit) (nc : ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x) :
    (AtMost P (1/3) ↔ HasBalance P (1/3)) ∧ (HasBalance P (1/3) ↔ Decomposes P) ∧
    (HasBalance P (1/3) → width P = 2) := by
  have le : HasBalance P (1/3) → AtMost P (1/3) :=
    fun h x y ne => h.2 ⟨x,y,ne,rfl⟩
  refine ⟨⟨fun b => (decompose localStep b).balance nc,le⟩,
    ⟨fun h => decompose localStep (le h),fun d => d.balance nc⟩,?_⟩
  intro h
  obtain ⟨B,_,cover,ord,blocks⟩ := decompose localStep (le h)
  refine width_eq_two_of_blocks nc B cover ord ?_
  intro b mem
  rcases blocks b mem with s|⟨x,y,z,e,lt,_⟩
  · exact .inl s
  · exact .inr ⟨x,y,z,e,lt⟩

end Aigner.Factor
