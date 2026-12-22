module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Components
public import Balance.PosetUpper

@[expose] public section

/-! Every internal comparison belongs to exactly one block between
successive ordinal cuts. Only existence is used in the proof below. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]


theorem enclosing {A : Finset α} {k : ℕ} (hk : k ≤ Fintype.card α)
    (wide : 2 ≤ spanR A k) :
    ∃ I J : Finset α, Component I J ∧ I.card < k ∧ k < J.card := by
  let pre := (univ : Finset α).powerset.filter (fun S => OrdinalCut S ∧ S.card ≤ k)
  let post := (univ : Finset α).powerset.filter (fun S => OrdinalCut S ∧ k ≤ S.card)
  have ne₁ : pre.Nonempty := ⟨∅,by simp [pre,cut_empty]⟩
  have ne₂ : post.Nonempty := ⟨univ,by simp [post,cut_all,hk]⟩
  obtain ⟨I,hI,left⟩ := exists_max_image pre Finset.card ne₁
  obtain ⟨J,hJ,right⟩ := exists_min_image post Finset.card ne₂
  obtain ⟨a,il⟩ := (mem_filter.mp hI).2
  obtain ⟨b,jr⟩ := (mem_filter.mp hJ).2
  have less : I.card < k := by
    have := a.thin A;by_contra! h
    rw [le_antisymm il h] at this;omega
  have greater : k < J.card := by
    have := b.thin A;by_contra! h
    rw [le_antisymm h jr] at this;omega
  refine ⟨I,J,⟨a,b,proper_of_size (a.sub b.down (by omega)) (by omega),?_⟩,less,greater⟩
  intro S s u v
  have t := card_lt_card u
  have w := card_lt_card v
  rcases le_total S.card k with le|le
  · exact (not_lt_of_ge (left S (by simp [pre,s,le]))) t
  exact (not_lt_of_ge (right S (by simp [post,s,le]))) w

theorem Two.pair_component {A : Finset α} (ch : Two A) {d : ℝ} (hd : 0 ≤ d)
    (pair : HasPair α d) :
    ∃ I J, Component I J ∧ 2 ≤ J.card-I.card ∧ HasOver d (piece A I J) := by
  obtain ⟨u,v,i,eq,o⟩ := (ch.all_pairs hd).mp pair
  obtain ⟨hk,f,g⟩ := ch.rows_split eq
  rw [f,g] at o
  have hi := o.2.1
  rw [FR_len] at hi
  have w : 2 ≤ spanR A u.length := by have := o.1;omega
  obtain ⟨I,J,c,l,r⟩ := enclosing hk w
  let m := u.length-I.card
  let n := J.card-u.length
  let s := wordR A I.card m
  let t := wordR A u.length n
  have e : piece A I J = s++t := by
    have len : J.card-I.card = m+n := by unfold m n;omega
    have len' : I.card+m = u.length := by unfold m;omega
    rw [piece,len,wordR_append,len']
  refine ⟨I,J,c,by omega,s,t,i,e,(piece_over c ch e d i).mp ?_⟩
  have a : I.card+s.length = u.length := by simp [s,m,Nat.add_sub_of_le l.le]
  rwa [a]

def Nonchain (α : Type*) [PartialOrder α] := ∃ x y : α, ¬x ≤ y ∧ ¬y ≤ x

theorem Two.some_wide {A : Finset α} (ch : Two A) (nc : Nonchain α) :
    ∃ k ≤ Fintype.card α, 2 ≤ spanR A k := by
  obtain ⟨x,y,a,b⟩ := nc
  obtain ⟨l,hl⟩ := ext_nonempty (univ : Finset α)
  have mem : ∀ z, z ∈ l := fun z => (ext_elements hl z).mpr (mem_univ z)
  have idx : l.idxOf x ≠ l.idxOf y := by
    intro e;exact a ((List.idxOf_inj (mem x)).mp e).le
  by_contra! none
  have ordered : ∀ i j : α, l.idxOf i < l.idxOf j → i ≤ j := by
    intro i j ij
    have hk : l.idxOf j ≤ Fintype.card α := by
      have t := (List.idxOf_lt_length_of_mem (mem j)).le
      rwa [ext_size hl,card_univ] at t
    obtain ⟨S,s,h⟩ := ch.cut_at hk (by have := none _ hk;omega)
    have m := level_stage hk hl
    have e := h.ident (S:=stage ∅ (l.idxOf j) l) (by rwa [s])
    have iIn := (mem_stage_iff hl i _).mpr ij
    have jOut := mt (mem_stage_iff hl j _).mp (lt_irrefl (l.idxOf j))
    rw [e] at iIn jOut
    exact h iIn jOut
  rcases lt_or_gt_of_ne idx with lt|gt
  · exact a (ordered x y lt)
  exact b (ordered y x gt)

end
end Balance
