module

public import ApplySingleton

@[expose] public section

/-! Weighting the comparison back up from R to P. A positive run
of the singleton's type always puts the singleton first. -/
namespace Aigner.Runs
open Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {R : P → Prop} {x y z : P}

lemma Frame.compare (h : Frame R x y z) (u v : Subtype R) :
    (∑ f ∈ starts x y, if f u.val < f v.val then (1:ℕ) else 0) =
    (before u v).card + ∑ g ∈ before u v, run z g := by
  rw [h.total (fun f => if f u.val < f v.val then (1:ℕ) else 0)
    (fun g _ => if g u < g v then 1 else 0)
    (fun _ _ _ p => by simp only [p.induces u v])]
  simp only [sum_ite_irrel,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,mul_zero,
    card_slots,← sum_filter]
  unfold before
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

lemma compare_count (o : Opening x y z) (e : EqualStarts x y z) (u v : Rem x y z) :
    (before u.val v.val).card = 3*(before u v).card +
      2*(∑ g ∈ before u v, U g) + ∑ g ∈ before u v, V g := by
  have b := split_sum o e (fun f => if f u.val < f v.val then (1:ℕ) else 0)
  rw [(frame21 o e).compare u v,(frame12 o e).compare u v,(frame13 o e).compare u v,
    sum_boole] at b
  change (before u.val v.val).card =
    ((before u v).card + ∑ g ∈ before u v, U g) +
    ((before u v).card + ∑ g ∈ before u v, U g) +
    ((before u v).card + ∑ g ∈ before u v, V g) at b
  rw [b]
  ring

lemma full_run {u v : Subtype R} {c : P} (ne : u ≠ v)
    (only : ∀ i : Subtype R, minimal i → (¬ c < i.val ↔ i = u)) :
    ∑ g ∈ before u v, run c g = total R c := by
  unfold before total
  rw [sum_filter]
  apply sum_congr rfl
  intro g hg
  split
  · rfl
  next h =>
    symm
    by_contra hn
    obtain ⟨i,hi,top⟩ := (run_spec c g 0).mp (Nat.pos_of_ne_zero hn)
    have m : minimal i := by
      intro j lt
      have q := Fin.lt_def.mp (mem_extensions.mp hg lt)
      omega
    obtain rfl := (only i m).mp (fun lt => (top i lt).ne hi.symm)
    exact h (lt_of_le_of_ne (Fin.le_def.mpr (hi ▸ Nat.zero_le _)) (g.injective.ne ne))

/-- The probability in the full poset is still strictly above a third. -/
theorem singleton_full (o : Opening x y z) (e : EqualStarts x y z)
    {u v : Rem x y z} {c d : P} (kinds : (c=z ∧ d=y) ∨ (c=y ∧ d=z))
    (ne : u ≠ v) (mu : minimal u) (mv : minimal v)
    (only : ∀ i : Rem x y z, minimal i → (¬ c < i.val ↔ i = u))
    (other : ¬ d < v.val) : 1/3 < prob P u.val v.val := by
  have te : total (rest x y z) c = total (rest x y z) d := by
    rcases kinds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact equal_runs o e
    · exact (equal_runs o e).symm
  have low := singleton_probability ne mu mv only other te
  have gt : (extensions (Rem x y z)).card < 3*(before u v).card := by
    have pos : (0:ℚ) < (extensions (Rem x y z)).card := by exact_mod_cast extensions_pos _
    change 1/3 < ((before u v).card:ℚ)/(extensions (Rem x y z)).card at low
    have l := (lt_div_iff₀ pos).mp low
    exact_mod_cast (show ((extensions (Rem x y z)).card:ℚ) < 3*(before u v).card by
      linarith only [l])
  by_contra! h
  have hi := at_most_third h
  rw [size o e,compare_count o e u v] at hi
  have fr := full_run ne only
  rcases kinds with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change ∑ g ∈ before u v, U g = totalU x d c at fr
    omega
  · change ∑ g ∈ before u v, V g = totalV x c d at fr
    have t := equal_runs o e
    omega

end Aigner.Runs
