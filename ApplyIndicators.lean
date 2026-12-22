module

public import ApplyEight

@[expose] public section

/-! Sections 5 and 6. The exterior comparison with a pair reduces to the
comparison with its member other than label 1. When a mask has not yet
occurred, the event is exactly the corresponding delay event. -/
namespace Aigner.Runs
open Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {x y z : P} {idx : P → ℕ}

def exterior (idx : P → ℕ) (n : ℕ) (p : P) :=
  (extensions P).filter fun f => ∃ v, n < idx v ∧ f v < f p
def I (idx : P → ℕ) (n : ℕ) (p : P) : ℚ := ((exterior idx n p).card:ℚ)/(extensions P).card

lemma Early.outside (a : Early x y z idx) (o : Opening x y z)
    (n : ℕ) (f : Ranks P) (hf : f ∈ extensions P) {p : P} {v : P} (hn : 3 ≤ n)
    (gt : n < idx v) : f v < f p ↔ f v < max (f x) (f p) := by
  obtain ⟨ox,oy,_⟩ := a.into_rem (u:=v) (by omega)
  have q := mem_extensions.mp hf (o.successors (a.eq_start o) _ ox oy).1
  simp [lt_max_iff,q.not_gt]

lemma Early.missing (a : Early x y z idx) {n : ℕ} {p : P}
    (no : ∀ i : Rem x y z, candidate (rest x y z) p i → n < idx i.val)
    (v : Rem x y z) (lt : ¬ p < v.val) : n < idx v.val := by
  let S := univ.filter (fun u : Rem x y z => u ≤ v)
  have ne : S.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  obtain ⟨u,hu,low⟩ := S.exists_min_image (fun w => idx w.val) ne
  have uv := (mem_filter.mp hu).2
  have m : minimal u := by
    intro w k
    exact (a.order w.val u.val k).not_ge (low w (mem_filter.mpr ⟨mem_univ _,k.le.trans uv⟩))
  exact (no u ⟨m,fun l => lt (l.trans_le uv)⟩).trans_le
    (low v (mem_filter.mpr ⟨mem_univ _,le_rfl⟩))

omit [PartialOrder P] in
lemma third_exists {f : Ranks P} {p q : P} (h : 2 < (f p).val) :
    ∃ v, v ≠ x ∧ v ≠ q ∧ v ≠ p ∧ f v < f p := by
  obtain ⟨l,hl⟩ := f.surjective ⟨0,by omega⟩
  obtain ⟨m,hm⟩ := f.surjective ⟨1,by omega⟩
  obtain ⟨n,hn⟩ := f.surjective ⟨2,by omega⟩
  have le (u : P) (z : (f u).val ≤ 2) : u ≠ p ∧ f u < f p := by
    have lt : f u < f p := Fin.lt_def.mpr (by omega)
    exact ⟨fun g => lt.ne (congrArg f g),lt⟩
  by_contra no
  have pair (u : P) (z : (f u).val ≤ 2) : u = x ∨ u = q :=
    or_iff_not_imp_left.mpr fun a => by
      by_contra b
      exact no ⟨u,a,b,le u z⟩
  have c := pair l (by simp [hl])
  have d := pair m (by simp [hm])
  have e := pair n (by simp [hn])
  rcases c with rfl|rfl <;> rcases d with rfl|rfl <;> rcases e with rfl|rfl <;>
    simp_all

lemma Early.absent (a : Early x y z idx) (o : Opening x y z)
    {n : ℕ} {p : P} (kind : p = y ∨ p = z) (hn : 3 ≤ n)
    (no : ∀ i : Rem x y z, candidate (rest x y z) p i → n < idx i.val) :
    I idx n p = lateProb p := by
  have eq : exterior idx n p = delays p := by
    ext f
    simp only [exterior,delays,mem_filter]
    apply and_congr_right
    intro hf
    constructor
    · rintro ⟨v,gt,lt⟩
      exact lt_of_le_of_lt (in_remainder o (a.eq_start o)
        ⟨v,a.into_rem (by omega)⟩ hf) (Fin.lt_def.mp lt)
    intro late
    have ex : ∃ v : Rem x y z, f v.val < f p := by
      rcases kind with rfl|rfl
      · obtain ⟨v,e1,e3,e2,l⟩ := third_exists (x:=x) (q:=z) late
        exact ⟨⟨v,e1,e2,e3⟩,l⟩
      · obtain ⟨v,e1,e2,e3,l⟩ := third_exists (x:=x) (q:=y) late
        exact ⟨⟨v,e1,e2,e3⟩,l⟩
    obtain ⟨v,lt⟩ := ex
    exact ⟨v.val,a.missing no v (fun k => lt.asymm (mem_extensions.mp hf k)),lt⟩
  rw [I,lateProb,eq]

theorem Early.missing_bounds (a : Early x y z idx) (o : Opening x y z)
    (b : AtMost P (1/3)) (pos : 0 < t x y z) {n : ℕ} (hn : 3 ≤ n) :
    ((∀ i : Rem x y z, candidate (rest x y z) y i → n < idx i.val) → 65/3000 ≤ I idx n y) ∧
    ((∀ i : Rem x y z, candidate (rest x y z) z i → n < idx i.val) → 130/3000 ≤ I idx n z) := by
  have h := a.mean_gt o b pos
  have e := a.eq_start o
  obtain ⟨l,r⟩ := delay_prob o e
  constructor
  · intro no
    rw [a.absent o (.inl rfl) hn no,l,Rank.runRatio,← div_mul_eq_div_div]
    apply (le_div_iff₀ (by linarith : 0 < (1+t x y z)*3)).mpr
    linarith
  · intro no
    rw [a.absent o (.inr rfl) hn no,r,Rank.exceptional]
    apply (le_div_iff₀ (by linarith : 0 < 3+3*t x y z)).mpr
    linarith

end
end Aigner.Runs
