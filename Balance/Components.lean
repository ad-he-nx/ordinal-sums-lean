module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Triple
public import Balance.Rescale

@[expose] public section

/-! A cut in a component has exactly the same two probabilities at the
corresponding layer of the full poset. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]

open Step

def piece (A I J : Finset α) := wordR A I.card (J.card-I.card)

theorem cut_rows {I A : Finset α} (h : OrdinalCut I) (ch : Two A) :
    FR A I.card = [E I] ∧ GR A I.card = [E (univ \ I)] := by
  obtain ⟨s,-⟩ := ch.cell_at (card_le_univ I) (i:=0) (by rw [h.thin];decide)
  have e := h.ident s
  rw [Nat.add_zero] at e
  simp [FR,GR,rowR,h.thin,e]

theorem piece_split {I J A : Finset α} (c : Component I J)
    {u v} (e : piece A I J=u++v) :
    I.card+u.length+v.length=J.card ∧
    wordR A I.card u.length=u ∧ wordR A (I.card+u.length) v.length=v := by
  unfold piece at e
  have h := card_lt_card c.strict
  have len := congrArg List.length e
  simp only [wordR_len,List.length_append] at len
  refine ⟨by omega,?_⟩
  rw [len,wordR_append] at e
  have a := congrArg (List.take u.length) e
  rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),List.take_left] at a
  rw [a] at e
  exact ⟨a,List.append_cancel_left e⟩

theorem piece_over {I J A : Finset α} (c : Component I J) (ch : Two A)
    {u v} (e : piece A I J=u++v) (d : ℝ) (i : ℕ) :
    Over d (FR A (I.card+u.length)) (GR A (I.card+u.length)) i ↔
      Over d (forward u [1]) (backward v [1]) i := by
  obtain ⟨len,hu,hv⟩ := piece_split c e
  have sz := card_le_univ J
  have f := ch.forward_word (k:=I.card) (n:=u.length) (by omega)
  have g := ch.backward_word (k:=I.card+u.length) (n:=v.length) (by omega)
  rw [hu,(cut_rows c.left ch).1,←scale_one (E I),scale_fwd] at f
  rw [hv,len,(cut_rows c.right ch).2,←scale_one (E (univ \ J)),scale_back] at g
  rw [←f,←g,scale_over (E_pos _) (E_pos _)]

theorem Two.layer_pair {A : Finset α} (ch : Two A) {k i : ℕ} {d : ℝ}
    (hk : k ≤ Fintype.card α) (cover : Over d (FR A k) (GR A k) i) :
    HasPair α d := by
  apply ch.from_cut
  have e : encode A = wordR A 0 k ++ wordR A k (Fintype.card α-k) := by
    rw [encode,←Nat.add_sub_of_le hk,wordR_append,Nat.zero_add,Nat.add_sub_cancel_left]
  obtain ⟨-,f,g⟩ := ch.rows_split e
  refine ⟨_,_,i,e,?_⟩
  rwa [f,g,wordR_len]

theorem Component.lift {I J A : Finset α} (c : Component I J) (ch : Two A)
    {d : ℝ} (h : HasOver d (piece A I J)) : HasPair α d := by
  obtain ⟨u,v,i,e,p⟩ := h
  have s := (piece_split c e).1
  have sz := card_le_univ J
  exact ch.layer_pair (by omega : I.card+u.length ≤ Fintype.card α)
    ((piece_over c ch e d i).mpr p)

theorem Component.tail {I J A : Finset α} (c : Component I J) (ch : Two A)
    {k n : ℕ} (h : I.card < k) (e : k+n=J.card) :
    Corridor (spanR A k) (wordR A k n) := by
  have sz := card_le_univ J
  induction n generalizing k with
  | zero =>
    rw [wordR,Corridor,show k=J.card by omega,c.right.thin]
  | succ n ih =>
    rw [wordR,Corridor,←span_step A (by omega)]
    exact ⟨c.wide ch h (by omega),ih (by omega) (by omega)⟩

theorem Component.shape {I J A : Finset α} (c : Component I J) (ch : Two A)
    (size : 2 ≤ J.card-I.card) :
    ∃ w, piece A I J=U::w ∧ w.length+1=J.card-I.card ∧ Corridor 2 w := by
  let m := J.card-I.card-1
  have sz : J.card-I.card=m+1 := by unfold m;omega
  have b := card_le_univ J
  have pos := c.wide ch (k:=I.card+1) (by omega) (by omega)
  have e := span_step A (k:=I.card) (by omega)
  rw [c.left.thin] at e
  have u : stepR A I.card = U ∧ spanR A (I.card+1)=2 := by
    generalize stepR A I.card=s at *
    cases s <;> simp [Step.left,Step.right] at e ⊢ <;> omega
  have t := c.tail ch (k:=I.card+1) (n:=m) (by omega) (by omega)
  rw [u.2] at t
  refine ⟨_,?_,by rw [wordR_len,sz],t⟩
  rw [piece,sz,wordR,u.1]

/-- General lower bound including ordinal sums, with the exact
exception class expressed solely in terms of the partial order. -/
theorem nonpagoda_lower {A : Finset α} (ch : Two A) (h : ¬ Pagoda α) :
    HasPair α lam := by
  obtain ⟨I,J,c,size,ne⟩ := ch.large_block h
  obtain ⟨w,e,len,corr⟩ := c.shape ch size
  apply c.lift ch
  rw [e]
  exact main_lower corr (by rintro rfl;simp at len;omega)
    (by rintro rfl;simp at len;omega)

#print axioms nonpagoda_lower
end
end Balance
