module

public import PreprintProofs.Aigner.ThreeStarts
public import PreprintProofs.Aigner.Induced

@[expose] public section

/-! Section 3. The law is on the actual finite sample
space of extensions of R. The fiber cardinality gives the exact
Radon–Nikodym factor under counting probability. -/
namespace Aigner.Runs
open scoped Classical
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P}

lemma split_sum (o : Opening x y z) (e : EqualStarts x y z)
    {M : Type} [AddCommMonoid M] (F : Ranks P → M) :
    ∑ f ∈ extensions P, F f =
      (∑ f ∈ starts y x, F f)+(∑ f ∈ starts x y, F f)+(∑ f ∈ starts x z, F f) := by
  rw [eq21 o e,eq12 o,eq13 o]
  have first : Disjoint (before y x) (middle x y z) := by
    refine Finset.disjoint_left.mpr ?_
    intro f a b
    exact (mem_before.mp a).2.asymm (mem_middle.mp b).2.1
  have second : Disjoint (before y x ∪ middle x y z) (before z y) := by
    refine Finset.disjoint_left.mpr ?_
    intro f a b
    obtain ⟨hf,zy⟩ := mem_before.mp b
    rcases Finset.mem_union.mp a with a | a
    · exact zy.asymm ((mem_before.mp a).2.trans (hf o.xz))
    · exact zy.asymm (mem_middle.mp a).2.2
  have all : before y x ∪ middle x y z ∪ before z y = extensions P := by
    apply Finset.eq_of_subset_of_card_le
    · intro f h
      simp only [Finset.mem_union,mem_before,mem_middle,mem_extensions] at h ⊢
      rcases h with (h|h)|h <;> exact h.1
    rw [Finset.card_union_of_disjoint second,Finset.card_union_of_disjoint first,
      start_partition o.xy o.xz o.yz]
  rw [← all,Finset.sum_union second,Finset.sum_union first]

lemma equal_counts (o : Opening x y z) (e : EqualStarts x y z) :
    (starts y x).card = (starts x y).card ∧ (starts x y).card = (starts x z).card := by
  rw [eq21 o e,eq12 o,eq13 o]
  have s : (middle x y z).card = (before y x).card := by
    rw [← e.saturated,Finset.card_image_of_injective _ (exchange_injective _ _)]
  refine ⟨s.symm,s.trans ?_⟩
  have hp : (0:ℚ) < (extensions P).card := by exact_mod_cast extensions_pos P
  have eq : ((before y x).card:ℚ)/(extensions P).card =
      ((before z y).card:ℚ)/(extensions P).card := e.two.trans e.oneThree.symm
  have he := congrArg (· * ((extensions P).card:ℚ)) eq
  rw [div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at he
  exact_mod_cast he

abbrev Rem (x y z : P) := Subtype (rest x y z)

noncomputable def U (g : Ranks (Rem x y z)) := run z g
noncomputable def V (g : Ranks (Rem x y z)) := run y g
noncomputable def totalU (x y z : P) := ∑ g ∈ extensions (Rem x y z), U g
noncomputable def totalV (x y z : P) := ∑ g ∈ extensions (Rem x y z), V g
noncomputable def t (x y z : P) : ℚ := (totalU x y z:ℚ)/(extensions (Rem x y z)).card

theorem equal_runs (o : Opening x y z) (e : EqualStarts x y z) :
    totalU x y z = totalV x y z := by
  have he := (equal_counts o e).2
  rw [(frame12 o e).count,(frame13 o e).count] at he
  exact Nat.add_left_cancel he

theorem size (o : Opening x y z) (e : EqualStarts x y z) :
    (extensions P).card = 3*((extensions (Rem x y z)).card+totalU x y z) := by
  have a := start_partition o.xy o.xz o.yz
  rw [← eq21 o e,← eq12 o,← eq13 o,(equal_counts o e).1,← (equal_counts o e).2,
    (frame12 o e).count] at a
  exact a.symm.trans (by unfold totalU U Rem; omega)

theorem weight (o : Opening x y z) (e : EqualStarts x y z)
    {g : Ranks (Rem x y z)} (hg : g ∈ extensions (Rem x y z)) :
    ((extensions P).filter (fun f => Induces f g)).card = 3+2*U g+V g := by
  have eq := split_sum o e (fun f => if Induces f g then (1:ℕ) else 0)
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  rw [(frame21 o e).fiber hg,(frame12 o e).fiber hg,(frame13 o e).fiber hg] at eq
  exact eq.trans (by unfold U V; omega)

theorem induced_law (o : Opening x y z) (e : EqualStarts x y z)
    {g : Ranks (Rem x y z)} (hg : g ∈ extensions (Rem x y z)) :
    (((extensions P).filter (fun f => Induces f g)).card:ℚ) / (extensions P).card =
      ((3+2*(U g:ℚ)+V g)/(3*(1+t x y z))) * (1/(extensions (Rem x y z)).card) := by
  have hp : (0:ℚ) < (extensions (Rem x y z)).card := by
    exact_mod_cast extensions_pos (Rem x y z)
  rw [weight o e hg,size o e]
  push_cast
  rw [div_mul_div_comm,mul_one,mul_assoc 3,add_mul,one_mul,t,div_mul_cancel₀ _ hp.ne']

end Aigner.Runs
