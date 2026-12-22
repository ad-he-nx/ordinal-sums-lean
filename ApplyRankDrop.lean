module

public import ApplyUpper

@[expose] public section

/-! Section 3, rank drop by two and the lower bound for the
first-place probability obtained from an adjacent comparison. -/
namespace Aigner.Runs
open OrderWords Aigner.Words Aigner.Deletion Finset
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

lemma upper_rest (o : Opening x y z) (e : EqualStarts x y z) :
    Upper (rel P) (labels P) (subsetLabels (rest x y z)) := by
  constructor
  · intro j h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_labels _
  intro i hi j _ edge
  obtain ⟨w,_,rfl⟩ := mem_image.mp hi
  obtain ⟨a,b,ha,rfl,lt⟩ := edge
  obtain rfl := label_inj ha
  have bx : b ≠ x := fun eq => o.min₁ w.val (eq ▸ lt)
  have by' : b ≠ y := fun eq => o.min₂ w.val (eq ▸ lt)
  have bz : b ≠ z := fun eq => w.property.1 (zpred o e w.val (eq ▸ lt))
  exact sub_mem (R:=rest x y z) ⟨b,bx,by',bz⟩

theorem rank_drop (o : Opening x y z) (e : EqualStarts x y z) (u : Rem x y z) :
    2 + meanRank u ≤ meanRank u.val := by
  rw [← sub_height u,← height_point u.val]
  apply two_wait (strict_rel P) (upper_rest o e) (sub_mem u)
  intro i m
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  obtain ⟨a,b,c⟩ := v.property
  obtain ⟨l,r⟩ := o.successors e _ a b
  refine ⟨label x,mem_labels x,?_⟩
  rcases r c with k|k
  · exact ⟨label y,mem_labels y,label_inj.ne o.xy,⟨x,v.val,rfl,rfl,l⟩,⟨y,v.val,rfl,rfl,k⟩⟩
  · exact ⟨label z,mem_labels z,label_inj.ne o.xz.ne,⟨x,v.val,rfl,rfl,l⟩,⟨z,v.val,rfl,rfl,k⟩⟩

lemma before_bound (o : Opening x y z) (e : EqualStarts x y z)
    (u v : Rem x y z) (ord : 2/3 ≤ prob P u.val v.val) :
    (2-t x y z)/3 ≤ prob (Rem x y z) u v := by
  have le : 2*(extensions P).card ≤ 3*(before u.val v.val).card := by
    have pos : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
    change 2/3 ≤ ((before u.val v.val).card:ℚ)/(extensions P).card at ord
    have l := (le_div_iff₀ pos).mp ord
    exact_mod_cast (show 2*((extensions P).card:ℚ) ≤ 3*(before u.val v.val).card by
      linarith only [l])
  rw [size o e,compare_count o e u v] at le
  have Ule : ∑ g ∈ before u v, U g ≤ totalU x y z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have Vle : ∑ g ∈ before u v, V g ≤ totalV x y z :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have eq := equal_runs o e
  have n : 2*(extensions (Rem x y z)).card ≤ 3*(before u v).card + totalU x y z := by omega
  have q : 2*((extensions (Rem x y z)).card:ℚ) ≤ 3*(before u v).card + totalU x y z :=
    by exact_mod_cast n
  have pos : (0:ℚ) < (extensions (Rem x y z)).card := by exact_mod_cast extensions_pos _
  change _ ≤ ((before u v).card:ℚ)/(extensions (Rem x y z)).card
  apply (le_div_iff₀ pos).mpr
  linarith only [q,t_mul x y z]

theorem next_bound (o : Opening x y z) (e : EqualStarts x y z)
    {u v : Rem x y z} (ne : u ≠ v) (mu : minimal u)
    (ord : 2/3 ≤ prob P u.val v.val) :
    (2-t x y z)/3 ≤ lead u * (meanRank v.val-2) := by
  apply (before_bound o e u v ord).trans
  apply (prob_le_height ne mu).trans
  apply mul_le_mul_of_nonneg_left _ (lead_nn u)
  linarith only [rank_drop o e v]

end Aigner.Runs
