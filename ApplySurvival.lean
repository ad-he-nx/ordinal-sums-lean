module

public import ApplyMisses

@[expose] public section

/-! Section 4. We work directly with the insertion weights. On
the event of k missed points the run of the specified kind is empty.
For every slot of the other run, the same survival bound holds. -/
namespace Aigner.Runs
open Aigner.Words Aigner.Deletion Finset OrderWords
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
variable {R : P → Prop}

def earlyCount (A : Subtype R → Prop) (W : Finset (Subtype R)) (f : Ranks P) :=
  (W.filter fun u => ∀ v, A v → f u.val < f v.val).card
def tailEvent (A : Subtype R → Prop) (W : Finset (Subtype R)) (k : ℕ) (f : Ranks P) : ℚ :=
  if k ≤ earlyCount A W f then 1 else 0
def tallyEvent (A : Subtype R → Prop) (W : Finset (Subtype R)) (k : ℕ) :=
  event (mark A) (mark (fun i => i ∈ W)) k

omit [PartialOrder P] in
lemma transfer_event (A : Subtype R → Prop) (W : Finset (Subtype R))
    (k : ℕ) {f : Ranks P} {g : Ranks (Subtype R)} (ind : Induces f g) :
    tailEvent A W k f = tallyEvent A W k (word g) := by
  have eq : earlyCount A W f = (earlier A W g).card := by
    unfold earlyCount earlier
    congr 1
    apply filter_congr
    intro u _
    simp only [ind u]
  simp only [tailEvent,eq,tallyEvent,event,word_misses]

lemma Frame.pull (h : Frame R x y z) (A : Subtype R → Prop) (W : Finset (Subtype R)) (k : ℕ) :
    ∑ f ∈ starts x y, tailEvent A W k f =
      (∑ w ∈ laws (rel (Subtype R)) (labels (Subtype R)), tallyEvent A W k w) +
      (∑ w ∈ laws (rel (Subtype R)) (labels (Subtype R)),
        extra (target R z) (mark A) (mark (fun i => i ∈ W)) k w) := by
  rw [h.total (tailEvent A W k) (fun g _ => tallyEvent A W k (word g))
    (fun _ _ _ p => transfer_event A W k p.induces),← sum_words,← sum_words,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  simp only [sum_const,nsmul_eq_mul,card_slots,extra,dur,find_run,tallyEvent,Nat.cast_add,
    Nat.cast_one,add_mul,one_mul]

lemma kind_total (o : Opening x y z) (e : EqualStarts x y z) {c : P} (h : c=z ∨ c=y) :
    t x y z * (extensions (Rem x y z)).card = total (rest x y z) c := by
  rw [t_mul]
  rcases h with rfl|rfl
  · rfl
  · exact congrArg Nat.cast (equal_runs o e)

lemma vanish (R : P → Prop) (c : P) (watch : ℕ → Bool) (k : ℕ) :
    (∑ w ∈ laws (rel (Subtype R)) (labels (Subtype R)),
      extra (target R c) (mark (candidate R c)) watch (k+1) w) = 0 :=
  sum_eq_zero (fun w h => no_survival R c watch k w h)

/-- The sum of the two tail probabilities, multiplied by the number
of full extensions. This is the term subtracted in (4). -/
theorem survival (o : Opening x y z) (e : EqualStarts x y z)
    (W : Finset (Rem x y z)) (later : ∀ u ∈ W, y < u.val ∧ z < u.val)
    (k : ℕ) :
    (∑ f ∈ extensions P, tailEvent (candidate (rest x y z) z) W (k+1) f) +
    (∑ f ∈ extensions P, tailEvent (candidate (rest x y z) y) W (k+1) f) ≤
      (2-Rank.runRatio (t x y z)) * (1-Rank.runRatio (t x y z))^(k+1) *
        (extensions P).card := by
  let R := rest x y z
  let H := mark (fun i : Rem x y z => i ∈ W)
  let r := rel (Rem x y z)
  let S := labels (Rem x y z)
  let E := Rank.runRatio (t x y z)
  have s := strict_rel (Rem x y z)
  have tp := t_pos x y z
  have ep : E ≤ 1 := (Rank.ratio_mono tp le_rfl).2.2
  have basic (c : P) (h : c=z ∨ c=y) :
      ∑ w ∈ laws r S, tallyEvent (candidate R c) W (k+1) w ≤
        (1-E)^(k+1) * (extensions (Rem x y z)).card := by
    have q := launch R c tp (kind_total o e h)
    have b := mul_le_mul_of_nonneg_right (unweighted s H ep q (k+1)) (mass_pos s S).le
    rw [score_mul s,← word_count] at b
    exact b
  have other (c d : P) (kinds : (c=z ∧ d=y) ∨ (c=y ∧ d=z)) :
      ∑ w ∈ laws r S, extra (target R d) (mark (candidate R c)) H (k+1) w ≤
        (1-E)^(k+1) * (t x y z * (extensions (Rem x y z)).card) := by
    have q := launch R c tp (kind_total o e (kinds.imp And.left And.left))
    have b := weighted s ep q (clear_run o e kinds W later) (k+1)
    rw [← dur_total,← kind_total o e (show d=z ∨ d=y from
      kinds.elim (fun h => .inr h.2) (fun h => .inl h.2))] at b
    exact b
  rw [split_sum o e (tailEvent (candidate R z) W (k+1)),
    split_sum o e (tailEvent (candidate R y) W (k+1))]
  simp only [(frame21 o e).pull,(frame12 o e).pull,(frame13 o e).pull]
  have simpl : (2-E) * (1-E)^(k+1) * ((extensions P).card:ℚ) =
      6*((1-E)^(k+1) * (extensions (Rem x y z)).card) +
      3*((1-E)^(k+1) * (t x y z * (extensions (Rem x y z)).card)) := by
    rw [scale o e]
    have em : E*(1+t x y z) = t x y z := div_mul_cancel₀ _ (by linarith : 1+t x y z ≠ 0)
    linarith only [congrArg (fun l : ℚ => l*(1-E)^(k+1)*(extensions (Rem x y z)).card) em]
  rw [simpl]
  linarith! only [vanish R z H k,vanish R y H k,basic z (.inl rfl),basic y (.inr rfl),
    other z y (.inl ⟨rfl,rfl⟩),other y z (.inr ⟨rfl,rfl⟩)]

end
end Aigner.Runs
