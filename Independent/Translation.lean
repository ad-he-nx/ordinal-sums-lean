module

public import Independent.Coefficients

@[expose] public section

/-!
Each integer coefficient represents the corresponding rational summand
multiplied by 3,000,000. The tail offsets refer to columns of the same
packet as the term. The delayed comparison accounts for both the
inversion against the last named point and the first exterior point.
-/
namespace Aigner.Runs.Scores
open Observations Prefix Finset Tails Coeff
open scoped Classical
noncomputable section

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem columns :
    (tests.zip witnesses).all (fun p => decide (p.1.column < p.2.d.length)) = true := by
  decide +kernel

lemma column_lt {j : ℕ} {t : Test} {w : Witness} (m : reference j = some (t,w)) :
    t.column < w.d.length :=
  of_decide_eq_true (List.all_eq_true.mp columns _ (List.mem_of_getElem? m))

variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
    {idx : P → ℕ} {d : Masks} {q h : ℕ}

lemma marked_eq (a : Early x y z idx) (hd : Realizes idx d)
    (len : 4 ≤ d.length) {p : P} (num : idx p = markedLabel q) (hi : idx p ≤ 3) (f : Ranks P) :
    afterOutside idx x d.length q f ↔ ∃ v, d.length < idx v ∧ f v < f p := by
  have pos := a.pos p
  constructor
  · rintro ⟨i,e,v,m,l⟩
    have eq := a.inj ((name_eq x hd (show 1 ≤ i.val+1 by omega) i.isLt).trans
      (e.trans num.symm))
    exact ⟨v,m,eq ▸ l⟩
  · rintro ⟨v,m,l⟩
    let i : Fin d.length := ⟨idx p-1,by omega⟩
    have e : i.val+1 = idx p := by dsimp [i]; omega
    have eq := a.inj ((name_eq x hd (show 1 ≤ i.val+1 by omega) i.isLt).trans e)
    exact ⟨i,e.trans num,v,m,eq.symm ▸ l⟩

omit [PartialOrder P] in
lemma cast_flip (h : ℕ) (D : Prop) (n i j : ℕ) (a : ℤ)
    (lo : 1 ≤ i) (lt : i < j) (hi : j ≤ n) (idx : P → ℕ) (x : P) (f : Ranks P) :
    (value n h (places idx x f) D (flip i j a) : ℚ) =
      a * crosses (named idx x i) (named idx x j) f := by
  rw [value_flip _ _ _ _ _ lo lt hi]
  simp only [places,rank,Nat.add_lt_add_iff_right,crosses,event,Fin.lt_def]
  split <;> simp_all only [Int.cast_zero,mul_zero,mul_one]

lemma cast_mark (a : Early x y z idx) (hd : Realizes idx d)
    (len : 4 ≤ d.length) {p : P} (num : idx p = markedLabel q) (hi : idx p ≤ 3)
    (h : ℕ) (f : Ranks P) (b : ℤ) :
    (value d.length h (places idx x f) (afterOutside idx x d.length q f)
      (Coeff.marked b) : ℚ) = b * late idx d.length p f := by
  rw [value_marked]
  simp only [marked_eq a hd len num hi f,late,event]
  split <;> simp

omit [PartialOrder P] in
lemma cast_position (n h i b : ℕ) (lo : 1 ≤ i) (hi : i ≤ n)
    (idx : P → ℕ) (x : P) (f : Ranks P) (D : Prop) :
    (value n h (places idx x f) D (position i b) : ℚ) =
      place (named idx x i) f * b := by
  rw [value_position n h _ _ b lo hi]
  simp [places,place]

omit [PartialOrder P] in
lemma cast_excess (n h i j b : ℕ) (lo : 1 ≤ i) (hi : i ≤ n) (lt : j < n)
    (idx : P → ℕ) (x : P) (f : Ranks P) (D : Prop) :
    (value n h (places idx x f) D (excess i j b) : ℚ) =
      b * event (fun g => rank (named idx x i) g > h+1+j) f := by
  rw [value_excess n h _ _ b lo hi lt]
  simp only [places,event,gt_iff_lt]
  by_cases f0 : h+1+j < rank (named idx x i) f <;> simp [f0]


set_option maxHeartbeats 850000 in
theorem Atom.translated (a : Early x y z idx) (hd : Realizes idx d) (len : 4 ≤ d.length)
    {t : Atom} (ck : t.verify d q h) (b : ℕ) (f : Ranks P) :
    (value d.length h (places idx x f) (afterOutside idx x d.length q f)
      (t.compile q d.length b) : ℚ) = 3000000 * (b * t.eval x y z idx d.length q f) := by
  obtain ⟨ox,oy,oz⟩ := a.start
  have n1 : named idx x 1 = x := a.inj ((name_eq x hd (by decide) (by omega)).trans ox.symm)
  have n2 : named idx x 2 = y := a.inj ((name_eq x hd (by decide) (by omega)).trans oy.symm)
  have n3 : named idx x 3 = z := a.inj ((name_eq x hd (by decide) (by omega)).trans oz.symm)
  cases t with
  | cap i c links =>
    obtain ⟨lo,hi,_⟩ := of_decide_eq_true ck
    rw [compile,eval,value_plus,Int.cast_add,cast_position _ _ _ _ lo hi,value_constant]
    push_cast
    ring
  | inv i j =>
    obtain ⟨lo,lt,hi⟩ := of_decide_eq_true ck
    rw [compile,eval,value_plus,Int.cast_add,cast_flip _ _ _ _ _ _ lo lt hi,value_constant]
    push_cast
    ring
  | rev12 =>
    rw [compile,eval,value_plus,Int.cast_add,cast_flip _ _ _ _ _ _ (by decide)
      (by decide) (by omega),value_constant,n1,n2]
    push_cast
    ring
  | rev23 =>
    rw [compile,eval,value_plus,Int.cast_add,cast_flip _ _ _ _ _ _ (by decide)
      (by decide) (by omega),value_constant,n2,n3]
    push_cast
    ring
  | short =>
    have eq : q = 2 := beq_iff_eq.mp ck
    subst q
    rw [compile,eval,value_plus,Int.cast_add,cast_mark a hd len (q:=2) oy (by omega),value_constant]
    push_cast
    ring
  | long =>
    have eq : q = 4 := beq_iff_eq.mp ck
    subst q
    rw [compile,eval,value_plus,Int.cast_add,cast_mark a hd len (q:=4) oz (by omega),value_constant]
    push_cast
    ring
  | delayAt i =>
    obtain ⟨cond,lo,hi⟩ := of_decide_eq_true ck
    have e := name_eq x hd (show 1 ≤ i by omega) hi
    have seven := lo.trans hi
    rcases cond with rfl|rfl
    · simp only [compile,eval,ite_true,value_plus,Int.cast_add,value_constant]
      rw [cast_position _ _ _ _ (by omega) hi,cast_mark a hd len (q:=3) oy (by omega),
        show markedLabel 3 = 2 by decide,cast_flip _ _ _ 2 d.length _ (by decide) (by omega) le_rfl,n2,delay,e]
      push_cast
      ring
    · simp only [compile,eval,show ¬ (5:ℕ) = 3 by decide,ite_false,value_plus,Int.cast_add,value_constant]
      rw [cast_position _ _ _ _ (by omega) hi,cast_mark a hd len (q:=5) oz (by omega),
        show markedLabel 5 = 3 by decide,cast_flip _ _ _ 3 d.length _ (by decide) (by omega) le_rfl,n3,delay,e]
      push_cast
      ring
  | tailAt j =>
    cases m : reference j with
    | none => simp [verify,m] at ck
    | some p =>
      obtain ⟨t,w⟩ := p
      simp only [verify,m,decide_eq_true_eq] at ck
      obtain ⟨wd,wh,lo,hi⟩ := ck
      have l := column_lt m
      rw [wd] at l
      simp only [compile,eval,m,value_plus,Int.cast_add,value_constant,wh]
      rw [cast_excess _ _ _ _ _ lo hi l]
      push_cast
      ring


theorem translate_sum (a : Early x y z idx) (hd : Realizes idx d) (len : 4 ≤ d.length)
    {ts : List (ℕ × Atom)}
    (ck : ts.all (fun p => decide (0 < p.1) && p.2.verify d q h)) (f : Ranks P) :
    (value d.length h (places idx x f) (afterOutside idx x d.length q f)
      (compileAll q d.length ts) : ℚ) = 3000000 * combine x y z idx d.length q ts f := by
  induction ts with
  | nil => simp [compileAll,value_zero,combine]
  | cons p ts ih =>
    obtain ⟨b,t⟩ := p
    simp only [List.all_cons,Bool.and_eq_true] at ck
    rw [compileAll,value_plus,Int.cast_add,Atom.translated a hd len ck.1.2,ih ck.2,
      combine,mul_add]

/-- Equality between the integer recursion and the rational sum over all
extensions, including the normalization used in the verification code. -/
theorem Packet.expansion (c : Packet) (a : Early x y z idx) (hd : Realizes idx c.d)
    (len : 4 ≤ c.d.length) (ck : c.verify) :
    (totalScore idx c.row : ℚ) = 3000000 *
      ∑ f ∈ extensions P, combine x y z idx c.d.length c.q c.weights f := by
  rw [(Shuffle.layout a hd c.fits).sum_extensions,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [compile_value c a hd f]
  exact translate_sum a hd len (q:=c.q) (h:=c.h) ck f

end
end Aigner.Runs.Scores
