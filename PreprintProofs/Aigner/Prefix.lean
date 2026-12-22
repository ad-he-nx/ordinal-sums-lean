module

public import Init

@[expose] public section

/-!
The one-child search in §5. Predecessor
masks are in increasing order of the labels. The initial masks are
0,0,1. A legal next mask is at least 3 and contains the predecessor
mask of each point it contains. The certificate checks the full list
of children, including branches that survive until eight labels.
-/
namespace Aigner.Prefix

abbrev Masks := List Nat

def closedFrom (m : Nat) : Nat → Masks → Bool
  | _, [] => true
  | j, a :: d => (!m.testBit j || (a &&& m == a)) && closedFrom m (j+1) d

def legal (d : Masks) (m : Nat) : Prop :=
  3 ≤ m ∧ m < 2^d.length ∧ closedFrom m 0 d = true

def children (d : Masks) : List Nat :=
  (List.range (2^d.length)).filter (fun m => decide (3 ≤ m) && closedFrom m 0 d)

theorem mem_children {d : Masks} {m : Nat} : m ∈ children d ↔ legal d m := by
  simp only [children,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,legal]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

def survival (d : Masks) :=
  d.length == 8 && !(d.contains 3) && !(d.contains 5)

/-- The mask, horizon and score file key of a scored prefix. -/
structure Label where
  q : Nat
  horizon : Nat
  key : Nat

def path (d : Masks) : Nat := d.foldl (fun u x => u*512+x) 1

def admissible (d : Masks) (q : Nat) : Bool :=
  if q == 0 then true
  else if q == 2 then !(d.contains 5)
  else if q == 4 then !(d.contains 3)
  else if q == 3 || q == 5 then
    !(d.contains q) || (d.count q == 1 && decide (d.idxOf (8-q) < d.idxOf q))
  else false

def checkLabel (d : Masks) (l : Label) : Bool :=
  decide (4 ≤ d.length ∧ d.length ≤ 10 ∧ 1 ≤ l.horizon ∧ l.horizon ≤ 31) &&
    l.key == path d && admissible d l.q

inductive Plan
  | common
  | score (label : Label)
  | fork (branches : List (Nat × Plan))

def verify : Nat → Masks → Plan → Bool
  | 0, _, _ => false
  | _+1, d, .common => survival d
  | _+1, d, .score l => !(survival d) && checkLabel d l
  | fuel+1, d, .fork bs =>
    decide (d.length < 10) && !(survival d) && (bs.map Prod.fst == children d) &&
      bs.all (fun r => verify fuel (d ++ [r.1]) r.2)

inductive Closed : Masks → Plan → Prop
  | common {d} : survival d = true → Closed d .common
  | score {d l} : checkLabel d l = true → Closed d (.score l)
  | fork {d bs} : d.length < 10 →
      (∀ m, legal d m → ∃ t, (m,t) ∈ bs) →
      (∀ m t, (m,t) ∈ bs → Closed (d ++ [m]) t) →
      Closed d (.fork bs)

theorem verify_sound {fuel d t} (h : verify fuel d t = true) : Closed d t := by
  induction fuel generalizing d t with
  | zero => simp [verify] at h
  | succ fuel ih =>
    cases t with
    | common => exact .common h
    | score l =>
      simp only [verify,Bool.and_eq_true] at h
      exact .score h.2
    | fork bs =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
      obtain ⟨⟨⟨lt,_⟩,eq⟩,all⟩ := h
      refine .fork lt ?_ (fun m t hm => ih (all (m,t) hm))
      intro m hm
      have mem : m ∈ bs.map Prod.fst := eq.symm ▸ (mem_children.mpr hm)
      obtain ⟨⟨j,t⟩,hj,e⟩ := List.mem_map.mp mem
      change j = m at e
      subst j
      exact ⟨t,hj⟩

inductive Scored : Masks → Plan → Masks → Label → Prop
  | here {s l} : Scored s (.score l) s l
  | descend {d bs m t s l} : (m,t) ∈ bs → Scored (d ++ [m]) t s l →
      Scored d (.fork bs) s l

/-- Apply any separately proved scoring and survival arguments.
The score inequalities are deliberately hypotheses here. -/
theorem Closed.eliminate {d t} (c : Closed d t) (P : Masks → Prop)
    (shared : ∀ s, survival s = true → P s)
    (scores : ∀ s l, Scored d t s l → checkLabel s l = true → P s)
    (branch : ∀ s, s.length < 10 → (∀ m, legal s m → P (s ++ [m])) → P s) :
    P d := by
  induction c with
  | common h => exact shared _ h
  | score h => exact scores _ _ .here h
  | fork h existsChild _ ih =>
    apply branch _ h
    intro m hm
    obtain ⟨u,mem⟩ := existsChild m hm
    exact ih m u mem (fun s l hs => scores s l (.descend mem hs))

def count : Nat → Plan → Nat
  | 0, _ => 0
  | _+1, .common => 0
  | _+1, .score _ => 1
  | fuel+1, .fork bs => (bs.map (fun r => count fuel r.2)).sum

end Aigner.Prefix
