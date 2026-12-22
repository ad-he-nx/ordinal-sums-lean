module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.Rows

@[expose] public section

/-! The invariant passed from the path argument to the finite checks.
Rows refer to *relative* positions, counting from the lower boundary. -/
namespace Balance
open Step

def num : ℤ := 348842373
def den : ℤ := 1000000000
def gap : ℤ := 302315254

def positive (x : Row) : Prop := ∀ i, i < x.length → 0 < at0 x i

def farther (right : Bool) (m i : ℕ) : Bool :=
  if right then decide (m < i) else decide (i < m)

def mask (right : Bool) (m : ℕ) (lo hi : Row) : Row :=
  (List.range lo.length).map fun i =>
    if farther right m i then (num-den) * at0 lo i else num * at0 hi i

@[simp] theorem length_mask (r m lo hi) :
    (mask r m lo hi).length = lo.length := by simp [mask]

theorem mask_at (r m lo hi) (i : ℕ) (h : i < List.length lo) :
    at0 (mask r m lo hi) i =
    if farther r m i then (num-den) * at0 lo i else num * at0 hi i := by
  rw [at0_in (by simpa using h)]
  simp [mask]

structure Good (f g : Row) (m : ℕ) : Prop where
  size : g.length = f.length
  member : m < f.length
  posF : positive f
  posG : positive g
  sides : ∀ r, 0 < dot (mask r m f f) g
  adjacent : ∀ i, i < f.length → (i+1=m ∨ m+1=i) → gap * at0 f i < num * at0 f m

inductive Trail : List Step → Row → Row → ℕ → Prop where
  | done {f g m} (good : Good f g m) (last : f.length = 1) : Trail [] f g m
  | more {s w f g m m'} (good : Good f (push s.dual g) m)
      (interior : 2 ≤ f.length)
      (step : m' + s.left = m ∨ m' + s.left = m+1)
      (tail : Trail w (push s f) g m') :
      Trail (s :: w) f (push s.dual g) m

theorem Trail.good {w f g m} (h : Trail w f g m) : Good f g m := by
  cases h with
  | done good _ => exact good
  | more good _ _ _ => exact good

theorem dot_compare {a b g : Row} {p q : ℤ} (hg : positive g)
    (hle : ∀ i, i < g.length → p * at0 a i ≤ q * at0 b i) :
    p * dot a g ≤ q * dot b g := by
  induction g generalizing a b with
  | nil => simp
  | cons x g ih =>
    have hx : 0 < x := hg 0 (by simp)
    have r := mul_le_mul_of_nonneg_right (hle 0 (by simp)) hx.le
    have htail := ih (a:=a.tail) (b:=b.tail)
      (fun i hi => hg (i+1) (by simp [hi])) (by
        intro i hi
        have z := hle (i+1) (by simp [hi])
        cases a <;> cases b <;> simp at z ⊢ <;> exact z)
    cases a <;> cases b <;> simp [dot] at htail r ⊢ <;> nlinarith

structure Box where
  lo : Row
  hi : Row
  m : ℕ
  rows : List Row

structure Fits (c : Box) (f g : Row) (m : ℕ) : Prop where
  loSize : c.lo.length = f.length
  hiSize : c.hi.length = f.length
  center : c.m = m
  bracket : ∃ p q : ℤ, 0 < p ∧ 0 < q ∧
    ∀ i, p * at0 c.lo i ≤ q * at0 f i ∧ q * at0 f i ≤ p * at0 c.hi i
  inequalities : ∀ a ∈ c.rows, a.length = f.length ∧ 0 < dot a g

def Box.go (c : Box) (s : Step) (j : ℕ) : Box :=
  let lo := push s c.lo
  let hi := push s c.hi
  ⟨lo,hi,j,mask false j lo hi :: mask true j lo hi :: c.rows.map (push s)⟩

theorem Box.go_lo (c : Box) (s : Step) (j : ℕ) :
    (c.go s j).lo = push s c.lo := rfl

theorem pushed_le {x y : Row} {p q : ℤ} (s : Step) (hxy : x.length = y.length)
    (h : ∀ i, p * at0 x i ≤ q * at0 y i) :
    ∀ i, p * at0 (push s x) i ≤ q * at0 (push s y) i := by
  intro i
  have hlen : (push s x).length = (push s y).length := by simp [hxy]
  by_cases hi : i < (push s x).length
  · rw [push_at _ _ _ hi,push_at _ _ _ (hlen ▸ hi),mul_add,mul_add]
    apply add_le_add _ (h _)
    cases i + s.left with
    | zero => simp
    | succ j => simpa using h j
  · rw [at0_out (Nat.le_of_not_gt hi),at0_out (v:=push s y) (by omega)]
    simp

theorem mask_relax (right m) {lo hi f g : Row} {p q : ℤ}
    (hl : lo.length = f.length) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ i, p * at0 lo i ≤ q * at0 f i ∧ q * at0 f i ≤ p * at0 hi i)
    (good : Good f g m) :
    0 < dot (mask right m lo hi) g := by
  have r : q * dot (mask right m f f) g ≤ p * dot (mask right m lo hi) g := by
    apply dot_compare good.posG
    intro i hi'
    rw [mask_at _ _ _ _ _ (by simpa [good.size] using hi'),
      mask_at _ _ _ _ _ (by simpa [hl,good.size] using hi')]
    obtain ⟨a,b⟩ := h i
    split <;> simp only [num,den] <;> nlinarith
  exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hq (good.sides right)) r) hp.le

theorem Fits.go {c : Box} {f g m j} {s : Step}
    (fit : Fits c f (push s.dual g) m) (good : Good (push s f) g j) (hf : 0 < List.length f) :
    Fits (c.go s j) (push s f) g j := by
  have lo : (push s c.lo).length = (push s f).length := by simp [fit.loSize]
  have hi : (push s c.hi).length = (push s f).length := by simp [fit.hiSize]
  obtain ⟨p,q,hp,hq,br⟩ := fit.bracket
  have bb : ∀ i, p * at0 (push s c.lo) i ≤ q * at0 (push s f) i ∧
      q * at0 (push s f) i ≤ p * at0 (push s c.hi) i :=
    fun i => ⟨pushed_le s fit.loSize (fun k => (br k).1) i,
              pushed_le s fit.hiSize.symm (fun k => (br k).2) i⟩
  refine ⟨lo,hi,rfl,⟨p,q,hp,hq,bb⟩,?_⟩
  intro a ha
  simp only [Box.go,List.mem_cons,List.mem_map] at ha
  rcases ha with rfl|rfl|⟨v,hv,rfl⟩
  · exact ⟨(length_mask ..).trans lo, mask_relax _ _ lo hp hq bb good⟩
  · exact ⟨(length_mask ..).trans lo, mask_relax _ _ lo hp hq bb good⟩
  · obtain ⟨sz,pos⟩ := fit.inequalities _ hv
    constructor
    · simp [sz]
    · rwa [dot_push s v g (by simp [good.size,sz]) (by omega)]
end Balance
