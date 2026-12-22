module

public import PreprintProofs.Aigner.Law
public import PreprintProofs.Aigner.RunSum

@[expose] public section

/-! Section 4. Rank totals in ℕ are convenient for
computing first moments without divisions. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

noncomputable def mass (v : P) := ∑ f ∈ extensions P, rank v f
noncomputable def meanRank (v : P) := (mass v:ℚ)/(extensions P).card

lemma totals (o : Opening x y z) (e : EqualStarts x y z) :
    3*mass x = 4*(extensions P).card ∧
    2*mass y = 4*(extensions P).card + moment (rest x y z) y ∧
    3*mass z = 8*(extensions P).card + 3*moment (rest x y z) z := by
  have cnt := start_partition o.xy o.xz o.yz
  rw [← eq21 o e,← eq12 o,← eq13 o] at cnt
  obtain ⟨eq,eq'⟩ := equal_counts o e
  have a := (frame12 o e).rank_sum
  have b := (frame21 o e).rank_sum
  have c := (frame13 o e).rank_sum
  unfold mass
  rw [split_sum o e (rank x),split_sum o e (rank y),split_sum o e (rank z),
    rank_first,rank_second,rank_first,rank_first,rank_second,rank_second]
  omega

lemma scale (o : Opening x y z) (e : EqualStarts x y z) :
    ((extensions P).card:ℚ) = 3*((extensions (Rem x y z)).card:ℚ)*(1+t x y z) := by
  have hp : (0:ℚ) < (extensions (Rem x y z)).card := by
    exact_mod_cast extensions_pos (Rem x y z)
  rw [size o e,t]
  conv_rhs => rw [mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  push_cast
  rfl


lemma mean_eq (v : P) : meanRank v * (extensions P).card = (mass v:ℚ) := by
  have hp : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  exact div_mul_cancel₀ _ hp.ne'

lemma mean_x (o : Opening x y z) (e : EqualStarts x y z) : meanRank x = 4/3 := by
  have p : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  have h : 3*(mass x:ℚ) = 4*(extensions P).card := by exact_mod_cast (totals o e).1
  apply mul_right_cancel₀ p.ne'
  linarith only [mean_eq x,h]

theorem means (o : Opening x y z) (e : EqualStarts x y z) :
    meanRank x = 4/3 ∧
    meanRank y = 2+((moment (rest x y z) y:ℚ)/(extensions (Rem x y z)).card)/(6*(1+t x y z)) ∧
    meanRank z = 8/3+((moment (rest x y z) z:ℚ)/(extensions (Rem x y z)).card)/(3*(1+t x y z)) := by
  have p : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  have hy : 2*(mass y:ℚ) = 4*(extensions P).card + moment (rest x y z) y := by
    exact_mod_cast (totals o e).2.1
  have hz : 3*(mass z:ℚ) = 8*(extensions P).card + 3*moment (rest x y z) z := by
    exact_mod_cast (totals o e).2.2
  refine ⟨mean_x o e,?_,?_⟩
  · have eq : ((extensions (Rem x y z)).card:ℚ)*(6*(1+t x y z)) =
        2*(extensions P).card := by rw [scale o e]; ring
    rw [← div_mul_eq_div_div,eq]
    apply mul_right_cancel₀ (mul_pos (by decide : (0:ℚ)<2) p).ne'
    rw [add_mul,div_mul_cancel₀ _ (mul_pos (by decide : (0:ℚ)<2) p).ne']
    linarith only [mean_eq y,hy]
  · have eq : ((extensions (Rem x y z)).card:ℚ)*(3*(1+t x y z)) =
        (extensions P).card := by rw [scale o e]; ring
    rw [← div_mul_eq_div_div,eq]
    apply mul_right_cancel₀ p.ne'
    rw [add_mul,div_mul_cancel₀ _ p.ne']
    linarith only [mean_eq z,hz]

end Aigner.Runs
