module

public import ApplyExterior
public import ApplyRows

@[expose] public section

/-!
For a fixed exterior order, count the linear extensions of a partial
ideal by their last letter. The words below are lists of actual points,
written last first. This distinguishes repeated exterior observations.
-/
namespace Aigner.Runs.Shuffle
open Observations Prefix Finset
open scoped Classical
noncomputable section
variable {P : Type} [Fintype P] [PartialOrder P] {n : ℕ} {idx : P → ℕ}
    {s : Row n} {U : State n} {vs w : List P} {i : Fin n}

structure Layout (idx : P → ℕ) (s : Row n) where
  pt : Fin n → P
  num : ∀ i, idx (pt i) = i.val+1
  inj : Function.Injective idx
  positive : ∀ u, 1 ≤ idx u
  mono : StrictMono idx
  edge : ∀ i j, j ∈ s.pred i ↔ pt j < pt i

namespace Layout
variable (L : Layout idx s)

omit [Fintype P] in
lemma pt_inj : Function.Injective L.pt := by
  intro i j h
  have t := congrArg idx h
  rw [L.num,L.num] at t
  exact Fin.ext (by omega)

omit [Fintype P] in
lemma small (i : Fin n) : idx (L.pt i) ≤ n := by rw [L.num]; omega

omit [Fintype P] in
lemma name {u : P} (le : idx u ≤ n) : ∃ i, u = L.pt i := by
  have pos := L.positive u
  exact ⟨⟨idx u-1,by omega⟩,L.inj (by rw [L.num]; dsimp; omega)⟩

def seen (w : List P) : State n := univ.filter (fun i => L.pt i ∈ w)
def outside (idx : P → ℕ) (n : ℕ) (w : List P) :=
  (w.filter (fun v => decide (n < idx v))).reverse

omit [Fintype P] in
lemma mem_seen : i ∈ L.seen w ↔ L.pt i ∈ w := by simp [seen]

omit [Fintype P] [PartialOrder P] in
lemma mem_outside {v : P} : v ∈ outside idx n w ↔ v ∈ w ∧ n < idx v := by
  simp [outside]

omit [Fintype P] in
lemma seen_named (w : List P) (i : Fin n) : L.seen (L.pt i :: w) = insert i (L.seen w) := by
  ext j
  simp only [mem_seen,List.mem_cons,mem_insert,L.pt_inj.eq_iff]

omit [Fintype P] in
lemma seen_outer (w : List P) {v : P} (h : n < idx v) : L.seen (v::w) = L.seen w := by
  ext i
  have e : L.pt i ≠ v := by intro e; exact h.not_ge (e ▸ L.small i)
  simp only [mem_seen,List.mem_cons,e,false_or]

omit [Fintype P] in
lemma out_named (w : List P) (i : Fin n) :
    outside idx n (L.pt i :: w) = outside idx n w := by
  simp [outside,(L.small i).not_gt]

omit [Fintype P] [PartialOrder P] in
lemma out_outer (w : List P) {v : P} (h : n < idx v) :
    outside idx n (v::w) = outside idx n w ++ [v] := by simp [outside,h]

def Valid (w : List P) : Prop := w.Nodup ∧ w.Pairwise fun a b => ¬ a < b

def group (vs : List P) (U : State n) : Finset (List P) :=
  ((univ : Finset (Finset P)).biUnion fun A => A.toList.permutations.toFinset).filter
    (fun w => Valid w ∧ L.seen w = U ∧ outside idx n w = vs)

lemma mem_group : w ∈ L.group vs U ↔ Valid w ∧ L.seen w = U ∧ outside idx n w = vs := by
  rw [group,mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  exact mem_biUnion.mpr ⟨w.toFinset,mem_univ _,List.mem_toFinset.mpr
    (List.mem_permutations.mpr (List.toFinset_toList h.1.1).symm)⟩

def lastNamed (w : List P) := ∃ i ws, w = L.pt i :: ws

def needed (vs : List P) : State n :=
  univ.filter fun i => ∃ v ∈ vs, L.pt i < v

omit [Fintype P] in
lemma mem_needed : i ∈ L.needed vs ↔ ∃ v ∈ vs, L.pt i < v := by simp [needed]

omit [Fintype P] in
lemma needed_nil : L.needed [] = ∅ := by simp [needed]

lemma needed_push (vs : List P) (v : P) :
    L.needed (vs ++ [v]) = L.needed vs ∪ required idx n v := by
  ext i
  rw [mem_union,L.mem_needed,L.mem_needed,required,mem_filter]
  constructor
  · rintro ⟨u,m,h⟩
    rcases List.mem_append.mp m with a|a
    · exact .inl ⟨u,a,h⟩
    obtain rfl := List.mem_singleton.mp a
    exact .inr ⟨mem_univ _,L.pt i,L.num i,h⟩
  · rintro (⟨u,m,h⟩|⟨_,u,e,h⟩)
    · exact ⟨u,List.mem_append_left _ m,h⟩
    obtain rfl := L.inj (e.trans (L.num i).symm)
    exact ⟨v,List.mem_append_right _ List.mem_cons_self,h⟩

/- An eligible named last letter is a maximal member of the ideal. -/
omit [Fintype P] in
lemma eligible (ideal : s.ideal U) (hi : i ∈ U) :
    i ∈ s.last U ↔ ∀ j ∈ U.erase i, ¬ L.pt i < L.pt j := by
  rw [Row.last,mem_toList,mem_filter]
  constructor
  · exact fun h j m e => notMem_erase i U (h.2 j m ((L.edge j i).mpr e))
  · intro mx
    refine ⟨hi,fun j m k hk => mem_erase.mpr ⟨?_,ideal j (mem_erase.mp m).2 hk⟩⟩
    rintro rfl
    exact mx j m ((L.edge j _).mp hk)


omit [Fintype P] in
lemma erase_ideal (m : i ∈ s.last U) : s.ideal (U.erase i) :=
  (mem_filter.mp (mem_toList.mp m)).2

lemma push_named (ideal : s.ideal U) (cover : L.needed vs ⊆ U) :
    L.pt i :: w ∈ L.group vs U ↔
      i ∈ s.last U ∧ L.needed vs ⊆ U.erase i ∧ w ∈ L.group vs (U.erase i) := by
  rw [L.mem_group,Valid,List.nodup_cons,List.pairwise_cons,L.seen_named,L.out_named]
  constructor
  · rintro ⟨⟨⟨new,nd⟩,free,good⟩,state,hout⟩
    have m : i ∈ U := state ▸ mem_insert_self _ _
    have seen : L.seen w = U.erase i := by
      rw [← state,erase_insert (mt L.mem_seen.mp new)]
    refine ⟨(L.eligible ideal m).mpr ?_,?_,L.mem_group.mpr ⟨⟨nd,good⟩,seen,hout⟩⟩
    · intro j hj
      rw [← seen] at hj
      exact free _ (L.mem_seen.mp hj)
    · intro j hj
      apply mem_erase.mpr
      refine ⟨?_,cover hj⟩
      rintro rfl
      obtain ⟨v,hv,l⟩ := L.mem_needed.mp hj
      rw [← hout] at hv
      exact free v (mem_outside.mp hv).1 l
  · rintro ⟨m,sub,h⟩
    obtain ⟨⟨nd,good⟩,seen,hout⟩ := L.mem_group.mp h
    have hi := Row.member m
    refine ⟨⟨⟨?_,nd⟩,?_,good⟩,(congrArg (insert i) seen).trans (insert_erase hi),hout⟩
    · intro mem
      exact notMem_erase i U (seen ▸ L.mem_seen.mpr mem)
    · intro v hv lt
      rcases le_or_gt (idx v) n with le|gt
      · obtain ⟨j,rfl⟩ := L.name le
        have mj : j ∈ L.seen w := L.mem_seen.mpr hv
        exact (L.eligible ideal hi).mp m j (seen ▸ mj) lt
      · have mem : v ∈ vs := hout ▸ (mem_outside.mpr ⟨hv,gt⟩ : v ∈ outside idx n w)
        exact notMem_erase i U (sub (L.mem_needed.mpr ⟨v,mem,lt⟩))

/-- The order on the exterior points has already been fixed. -/
def Exterior (idx : P → ℕ) (n : ℕ) (vs : List P) :=
  vs.Nodup ∧ (∀ v ∈ vs, n < idx v) ∧ vs.Pairwise fun a b => ¬ b < a

lemma push_outer {v : P} (out : Exterior idx n (vs ++ [v])) :
    v::w ∈ L.group (vs ++ [v]) U ↔ w ∈ L.group vs U := by
  have large := out.2.1 v (List.mem_append_right _ List.mem_cons_self)
  rw [L.mem_group,L.mem_group,Valid,Valid,List.nodup_cons,List.pairwise_cons,L.seen_outer _ large,
    out_outer _ large,List.append_cancel_right_eq]
  constructor
  · rintro ⟨⟨⟨_,nd⟩,_,p⟩,a,b⟩
    exact ⟨⟨nd,p⟩,a,b⟩
  · rintro ⟨⟨nd,p⟩,a,b⟩
    refine ⟨⟨⟨?_,nd⟩,?_,p⟩,a,b⟩
    · intro h
      have q : v ∈ vs := b ▸ (mem_outside.mpr ⟨h,large⟩ : v ∈ outside idx n w)
      exact (List.nodup_append.mp out.1).2.2 v q v List.mem_cons_self rfl
    · intro u hu lt
      have bigger := large.trans (L.mono lt)
      have q : u ∈ vs := b ▸ (mem_outside.mpr ⟨hu,bigger⟩ : u ∈ outside idx n w)
      exact (List.pairwise_append.mp out.2.2).2.2 u q v List.mem_cons_self lt

def cost : List P → ℤ
  | [] => s.z
  | v::w =>
    cost w + if hi : idx v ≤ n then
        s.charge (outside idx n w).length (L.seen (v::w)) ⟨idx v-1,by
          have := L.positive v; omega⟩
      else s.fee (outside idx n w).length (L.seen w)

omit [Fintype P] in
lemma cost_named (g : L.seen (L.pt i::w) = U) (h : outside idx n w = vs) :
    L.cost (L.pt i::w) = L.cost w + s.charge vs.length U i := by
  rw [cost,dite_eq_left (L.small i),g,h]
  congr 2
  exact Fin.ext (by simp [L.num])

omit [Fintype P] in
lemma cost_outer {v : P} (gt : n < idx v) (g : L.seen w = U) (h : outside idx n w = vs) :
    L.cost (v::w) = L.cost w + s.fee vs.length U := by
  rw [cost,dite_eq_right gt.not_ge,g,h]

def entry (w : List P) : Batch := (1,L.cost w)
def answer (vs : List P) (U : State n) : Batch :=
  if L.needed vs ⊆ U then ∑ w ∈ L.group vs U, L.entry w else 0
def seed (vs : List P) (U : State n) : Batch :=
  ∑ w ∈ L.group vs U with ¬ L.lastNamed w, L.entry w


def addCharge (z : ℤ) : Batch →+ Batch where
  toFun := shift z
  map_zero' := by simp [shift]
  map_add' a b := by
    ext <;> simp [shift]; ring

def allowedTail (vs : List P) (U : State n) (i : Fin n) :=
  if L.needed vs ⊆ U.erase i then L.group vs (U.erase i) else ∅

lemma mem_allowed : w ∈ L.allowedTail vs U i ↔
    L.needed vs ⊆ U.erase i ∧ w ∈ L.group vs (U.erase i) := by
  by_cases h : L.needed vs ⊆ U.erase i <;> simp [allowedTail,h]

lemma counted (vs : List P) (U : State n) (i : Fin n) :
    L.answer vs (U.erase i) = ∑ w ∈ L.allowedTail vs U i, L.entry w := by
  by_cases h : L.needed vs ⊆ U.erase i <;> simp [answer,allowedTail,h]

lemma named_sum (ideal : s.ideal U) (cover : L.needed vs ⊆ U) :
    (∑ i ∈ (s.last U).toFinset, shift (s.charge vs.length U i) (L.answer vs (U.erase i))) =
      ∑ w ∈ L.group vs U with L.lastNamed w, L.entry w := by
  let B (i : Fin n) := addCharge (s.charge vs.length U i)
  change (∑ i ∈ (s.last U).toFinset, B i (L.answer vs (U.erase i))) = _
  simp only [L.counted vs U,map_sum]
  rw [← sum_sigma (σ:=fun _ => List P) (s.last U).toFinset (L.allowedTail vs U)
    (fun p => B p.1 (L.entry p.2))]
  refine sum_bij (fun p _ => L.pt p.1::p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨m,l⟩ := mem_sigma.mp hp
    exact mem_filter.mpr ⟨(L.push_named ideal cover).mpr
      ⟨List.mem_toFinset.mp m,L.mem_allowed.mp l⟩,p.1,p.2,rfl⟩
  · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ e
    obtain ⟨a,b⟩ := List.cons.inj e
    dsimp at a b
    obtain rfl := L.pt_inj a
    obtain rfl := b
    rfl
  · intro w hw
    obtain ⟨h,i,v,rfl⟩ := mem_filter.mp hw
    obtain ⟨m,l⟩ := (L.push_named ideal cover).mp h
    exact ⟨⟨i,v⟩,mem_sigma.mpr ⟨List.mem_toFinset.mpr m,L.mem_allowed.mpr l⟩,rfl⟩
  · intro p hp
    obtain ⟨m,l⟩ := mem_sigma.mp hp
    have h := (L.push_named ideal cover).mpr ⟨List.mem_toFinset.mp m,L.mem_allowed.mp l⟩
    have g := L.mem_group.mp h
    rw [L.out_named] at g
    change shift _ (1,L.cost p.2) = (1,L.cost (L.pt p.1 :: p.2))
    rw [L.cost_named g.2.1 g.2.2]
    simp [shift]

lemma answer_eq (ideal : s.ideal U) (cover : L.needed vs ⊆ U) :
    L.answer vs U =
      (∑ i ∈ (s.last U).toFinset, shift (s.charge vs.length U i) (L.answer vs (U.erase i))) +
        L.seed vs U := by
  rw [answer,ite_eq_left cover,L.named_sum ideal cover,seed,sum_filter_add_sum_filter_not]

omit [Fintype P] in
lemma named_or_outer {v : P} (h : ¬ L.lastNamed (v::w)) : n < idx v := by
  by_contra! l
  obtain ⟨i,rfl⟩ := L.name l
  exact h ⟨i,w,rfl⟩

lemma seed_nil (U : State n) : L.seed [] U = if U = ∅ then (1,s.z) else (0,0) := by
  have eq : ((L.group [] U).filter fun w => ¬ L.lastNamed w) =
      if U = ∅ then {[]} else ∅ := by
    ext w
    rw [mem_filter,L.mem_group]
    cases w with
    | nil =>
      by_cases h : U = ∅
      · simp [Valid,lastNamed,seen,outside,h]
      · simp [Valid,lastNamed,seen,outside,h,Ne.symm h]
    | cons v w =>
      have bad : ¬ (outside idx n (v::w) = [] ∧ ¬ L.lastNamed (v::w)) := by
        rintro ⟨hout,h⟩
        rw [out_outer _ (L.named_or_outer h)] at hout
        simp at hout
      split <;> simp only [notMem_empty,mem_singleton,List.cons_ne_nil,iff_false] <;>
        exact fun h => bad ⟨h.1.2.2,h.2⟩
  rw [seed,eq]
  split <;> simp [entry,cost]
  rfl

lemma seed_outer {v : P} (out : Exterior idx n (vs ++ [v]))
    (cover : L.needed (vs ++ [v]) ⊆ U) :
    L.seed (vs ++ [v]) U = shift (s.fee vs.length U) (L.answer vs U) := by
  have sub : L.needed vs ⊆ U := by
    rw [L.needed_push] at cover
    exact subset_trans subset_union_left cover
  have gt := out.2.1 v (List.mem_append_right _ List.mem_cons_self)
  symm
  change addCharge _ (L.answer vs U) = _
  rw [answer,ite_eq_left sub,map_sum,seed]
  refine sum_bij (fun w _ => v::w) ?_ ?_ ?_ ?_
  · intro w hw
    refine mem_filter.mpr ⟨(L.push_outer out).mpr hw,?_⟩
    rintro ⟨i,u,e⟩
    exact gt.not_ge ((List.cons.inj e).1.symm ▸ L.small i)
  · exact fun _ _ _ _ e => (List.cons.inj e).2
  · rintro (_|⟨u,w⟩) m
    · have h := (L.mem_group.mp (mem_filter.mp m).1).2.2
      simp [outside] at h
    · obtain ⟨h,a⟩ := mem_filter.mp m
      have eq := (L.mem_group.mp h).2.2
      rw [out_outer _ (L.named_or_outer a)] at eq
      obtain rfl := List.singleton_inj.mp (List.append_inj_right' eq rfl)
      exact ⟨w,(L.push_outer out).mp h,rfl⟩
  · intro w hw
    obtain ⟨_,g,h⟩ := L.mem_group.mp hw
    change shift _ (1,L.cost w) = (1,L.cost (v::w))
    rw [L.cost_outer gt g h]
    simp [shift]


lemma fold_sum (f : Fin n → Batch) (z : Batch) (xs : List (Fin n)) (nd : xs.Nodup) :
    xs.foldr (fun i a => (numbers n).pair (f i) a) z = (∑ i ∈ xs.toFinset, f i) + z := by
  induction xs with
  | nil => simp
  | cons i l ih =>
    obtain ⟨nm,h⟩ := List.nodup_cons.mp nd
    rw [List.foldr_cons,ih h,List.toFinset_cons,sum_insert (by simpa using nm),add_assoc]
    rfl

lemma fill (vs : List P) (B : Table n Batch)
    (start : ∀ U, s.ideal U → L.needed vs ⊆ U → B U = L.seed vs U) (d : ℕ)
    (U : State n) (ideal : s.ideal U) (fuel : U.card < d) :
    s.fill (numbers n) vs.length (L.needed vs) B d U = L.answer vs U := by
  induction d generalizing U with
  | zero => omega
  | succ d ih =>
    rw [Row.fill]
    by_cases cover : L.needed vs ⊆ U
    · rw [ite_eq_left cover,fold_sum _ _ (s.last U) (nodup_toList _),L.answer_eq ideal cover,
        start _ ideal cover]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have m := List.mem_toFinset.mp hi
      have small : (U.erase i).card < d := by
        have := card_lt_card (erase_ssubset (Row.member m))
        omega
      rw [ih _ (erase_ideal m) small]
      rfl
    · rw [ite_eq_right cover,answer,ite_eq_right cover]
      rfl

def Counts (vs : List P) (B : Table n Batch) := ∀ U, s.ideal U → B U = L.answer vs U

lemma initial : L.Counts [] s.initial := by
  intro U ideal
  rw [Row.initial]
  conv_lhs => arg 4; rw [← L.needed_nil]
  apply L.fill [] _ (fun U _ _ => (L.seed_nil U).symm) _ _ ideal
  simpa using (card_le_univ U)

lemma advance {v : P} (out : Exterior idx n (vs ++ [v])) {B : Table n Batch}
    (h : L.Counts vs B) :
    L.Counts (vs ++ [v]) (s.advance (numbers n) vs.length (L.needed (vs ++ [v])) B) := by
  intro U ideal
  rw [Row.advance,show vs.length+1 = (vs ++ [v]).length by simp]
  refine L.fill _ _ ?_ _ _ ideal (by simpa using card_le_univ U)
  intro V ok cover
  rw [L.seed_outer out cover,h V ok]
  rfl

omit [Fintype P] in
lemma take_ext {ys : List P} (h : Exterior idx n (vs ++ ys)) : Exterior idx n vs :=
  ⟨(List.nodup_append.mp h.1).1,fun v m => h.2.1 v (List.mem_append_left _ m),
    (List.pairwise_append.mp h.2.2).1⟩

lemma run (ys : List P) (vs : List P) (out : Exterior idx n (vs ++ ys)) (B : Table n Batch)
    (h : L.Counts vs B) :
    L.Counts (vs ++ ys) (s.run (numbers n) vs.length (history idx n (L.needed vs) ys) B) := by
  induction ys generalizing vs B with
  | nil => simpa [history,Row.run] using h
  | cons v ys ih =>
    have e : vs ++ v::ys = (vs ++ [v]) ++ ys := by simp
    rw [e] at out ⊢
    rw [history,← L.needed_push,Row.run]
    have new := ih (vs ++ [v]) out _ (L.advance (take_ext out) h)
    simpa only [List.length_append,List.length_singleton] using new

theorem computed (out : Exterior idx n vs) :
    ((s.strings (history idx n ∅ vs)).map Prod.snd).sum =
      ∑ w ∈ L.group vs univ, L.cost w := by
  have full : s.ideal (univ : State n) := fun _ _ => subset_univ _
  have sums := L.run vs [] (by simpa using out) _ L.initial univ full
  simp only [List.nil_append,List.length_nil,L.needed_nil,answer,ite_eq_left (subset_univ _)] at sums
  change (tally (s.strings (history idx n ∅ vs))).2 = _
  rw [Row.exact_total,sums]
  exact map_sum (AddMonoidHom.snd ℤ ℤ) L.entry _


def reversed (f : Ranks P) := (List.ofFn f.symm).reverse

omit [PartialOrder P] in
lemma out_reversed (idx : P → ℕ) (n : ℕ) (f : Ranks P) :
    outside idx n (reversed f) = outsideList idx n f := by
  simp [outside,reversed,List.filter_reverse,outsideList]

omit [PartialOrder P] in
lemma rev_mem (f : Ranks P) (u : P) : u ∈ reversed f := by
  simp only [reversed,List.mem_reverse,List.mem_ofFn]
  exact ⟨f u,f.symm_apply_apply _⟩

omit [PartialOrder P] in
lemma rev_inj : Function.Injective (reversed (P:=P)) := by
  intro f g h
  have eq := List.reverse_injective h
  have e : f.symm = g.symm := Equiv.ext (fun i => congrFun (List.ofFn_injective eq) i)
  exact congrArg Equiv.symm e

lemma image_group {f : Ranks P} (hf : f ∈ extensions P) :
    reversed f ∈ L.group (outsideList idx n f) univ := by
  rw [L.mem_group,out_reversed]
  refine ⟨⟨?_,?_⟩,?_,rfl⟩
  · exact List.nodup_reverse.mpr (List.nodup_ofFn.mpr f.symm.injective)
  · rw [reversed,List.pairwise_reverse,List.pairwise_ofFn]
    intro i j ij e
    have := (mem_extensions.mp hf) e
    rw [f.apply_symm_apply,f.apply_symm_apply] at this
    exact ij.asymm this
  · ext i
    simp only [L.mem_seen,rev_mem,mem_univ]

lemma outside_valid {f : Ranks P} (hf : f ∈ extensions P) (idx : P → ℕ) (n : ℕ) :
    Exterior idx n (outsideList idx n f) := by
  refine ⟨(List.nodup_ofFn.mpr f.symm.injective).filter _,
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2,?_⟩
  have ord : (List.ofFn f.symm).Pairwise fun a b => ¬ b < a := by
    rw [List.pairwise_ofFn]
    intro i j ij e
    have := (mem_extensions.mp hf) e
    rw [f.apply_symm_apply,f.apply_symm_apply] at this
    exact ij.asymm this
  exact ord.filter _

lemma full_group (all : ∀ u, n < idx u → u ∈ vs) (hw : w ∈ L.group vs univ) :
    ∃ f ∈ extensions P, reversed f = w := by
  obtain ⟨⟨nd,pair⟩,seen,ext⟩ := L.mem_group.mp hw
  have mem (x : P) : x ∈ w := by
    rcases le_or_gt (idx x) n with le|gt
    · obtain ⟨i,rfl⟩ := L.name le
      exact L.mem_seen.mp (by rw [seen]; exact mem_univ i)
    · exact (mem_outside.mp (ext.symm ▸ all x gt : x ∈ outside idx n w)).1
  have nd' := List.nodup_reverse.mpr nd
  have occurs (u : P) : u ∈ w.reverse := List.mem_reverse.mpr (mem u)
  have length : w.reverse.length = Fintype.card P := by
    have eq : w.reverse.toFinset = univ := by ext u; simp [mem]
    rw [← List.toFinset_card_of_nodup nd',eq,card_univ]
  let F : P → Fin (Fintype.card P) :=
    fun u => ⟨w.reverse.idxOf u,(List.idxOf_lt_length_iff.mpr (occurs u)).trans_eq length⟩
  have inj : Function.Injective F :=
    fun u _ e => (List.idxOf_inj (occurs u)).mp (congrArg Fin.val e)
  let f := Equiv.ofBijective F
    ((Fintype.bijective_iff_injective_and_card F).mpr ⟨inj,(Fintype.card_fin _).symm⟩)
  refine ⟨f,mem_extensions.mpr ?_,?_⟩
  · intro u v lt
    have d := f.injective.ne lt.ne
    rcases lt_or_gt_of_ne d with l|l
    · exact l
    have r : w.reverse.Pairwise (fun i j => ¬ j < i) := List.pairwise_reverse.mpr pair
    have t := List.pairwise_iff_getElem.mp r _ _
      (List.idxOf_lt_length_iff.mpr (occurs v)) (List.idxOf_lt_length_iff.mpr (occurs u)) l
    rw [List.getElem_idxOf,List.getElem_idxOf] at t
    exact (t lt).elim
  · suffices List.ofFn f.symm = w.reverse by simp [reversed,this]
    apply List.ext_getElem (List.length_ofFn.trans length.symm)
    intro i hi hw
    rw [List.getElem_ofFn]
    let j : Fin (Fintype.card P) := ⟨i,hw.trans_eq length⟩
    have e : w.reverse.idxOf (f.symm j) = i := congrArg Fin.val (f.apply_symm_apply j)
    exact (List.idxOf_inj (occurs (f.symm j))).mp (e.trans (nd'.idxOf_getElem i hw).symm)


/-- The observation recursion sums each linear extension once. No estimate,
test for positivity, or assumption on the scores is used. -/
theorem sum_extensions :
    totalScore idx s = ∑ f ∈ extensions P, L.cost (reversed f) := by
  have maps : ∀ f ∈ extensions P, outsideList idx n f ∈ exteriors idx n :=
    fun _ m => mem_image_of_mem _ m
  rw [totalScore,← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun vs hv => ?_
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
  rw [L.computed (outside_valid hg idx n)]
  have all (u : P) (h : n < idx u) : u ∈ outsideList idx n g := by
    rw [← out_reversed,mem_outside]
    exact ⟨rev_mem g u,h⟩
  symm
  refine sum_bij (fun f _ => reversed f) ?_ (fun _ _ _ _ h => rev_inj h) ?_ (fun _ _ => rfl)
  · intro f m
    obtain ⟨a,b⟩ := mem_filter.mp m
    rw [← b]
    exact L.image_group a
  · intro w m
    obtain ⟨f,hf,rfl⟩ := L.full_group all m
    have e := (L.mem_group.mp m).2.2
    rw [out_reversed] at e
    exact ⟨f,mem_filter.mpr ⟨hf,e⟩,rfl⟩

end Layout

variable {x y z : P} {d : Masks} {l : Label}

/-- The mask data specify the named part of the order uniquely. -/
def layout (a : Early x y z idx) (hd : Realizes idx d) {s : Row d.length}
    (fit : Fits d l s) : Layout idx s where
  pt i := Scores.named idx x (i.val+1)
  num i := Scores.name_eq x hd (by omega) i.isLt
  inj := a.inj
  positive := a.pos
  mono := fun _ _ h => a.order _ _ h
  edge := by
    intro i j
    rw [fit.pred]
    obtain ⟨u,hu,showu⟩ := hd _ _ (List.getElem?_eq_getElem i.isLt)
    have h : Scores.named idx x (i.val+1) = u :=
      a.inj ((Scores.name_eq x hd (by omega) i.isLt).trans hu.symm)
    rw [h,showu]
    have hj := Scores.name_eq x hd (show 1 ≤ j.val+1 by omega) j.isLt
    constructor
    · rintro ⟨v,hv,lt⟩
      obtain rfl := a.inj (hv.trans hj.symm)
      exact lt
    · exact fun h => ⟨_,hj,h⟩

end
end Aigner.Runs.Shuffle
