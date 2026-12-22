module

/- Adapted for the Lean 4.36 module system. See NOTICE.md at project root. -/

public import Balance.RectTests
public import Balance.Tally

@[expose] public section

/-! A corridor of length 52+16n with a central reflection. -/
namespace Balance
open Finset
open scoped Classical
noncomputable section

open Step

def copies : ℕ → List Step
  | 0 => []
  | n+1 => Q ++ copies n

def halfWord (n : ℕ) := P ++ copies n
def family (n : ℕ) := halfWord n ++ (middle ++ reflect (halfWord n))

theorem copies_append (n : ℕ) : copies (n+1) = copies n ++ Q := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    calc
      copies (n+1+1) = Q ++ copies (n+1) := rfl
      _ = Q ++ (copies n ++ Q) := congrArg (Q ++ ·) ih
      _ = (Q ++ copies n) ++ Q := (List.append_assoc _ _ _).symm
      _ = copies (n+1) ++ Q := rfl

@[simp] theorem copies_len (n : ℕ) : (copies n).length = 8*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,List.length_append,ih,show Q.length=8 by decide];omega

@[simp] theorem half_len (n : ℕ) : (halfWord n).length = 25+8*n := by
  rw [halfWord,List.length_append,copies_len];rfl

theorem family_len (n : ℕ) : (family n).length = 52+16*n := by
  simp only [family,List.length_append,reflect_len,half_len,show middle.length=2 by decide]
  omega

def thick : ℕ → List Step → ℕ → Bool
  | n, [], m => decide (n=m)
  | n, s::w, m => decide (2 ≤ n) && thick (n+s.right-s.left) w m

theorem thick_join {n w m v} (h : thick n w m = true) (c : Corridor m v) :
    Corridor n (w++v) := by
  induction w generalizing n with
  | nil =>
    simp [thick] at h
    subst n;exact c
  | cons s w ih =>
    simp only [thick,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,ih h.2⟩

theorem copies_join (n : ℕ) {v} (c : Corridor 2 v) : Corridor 2 (copies n ++ v) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    rw [copies,List.append_assoc]
    exact thick_join (by decide +kernel : thick 2 Q 2 = true) ih

theorem reflected_half (n : ℕ) : Corridor 2 (reflect (halfWord n)) := by
  induction n with
  | zero =>
    have h := thick_join (by decide +kernel : thick 2 (reflect P) 1 = true)
      (show Corridor 1 [] by rfl)
    simpa [halfWord,copies] using h
  | succ n ih =>
    rw [halfWord,copies_append,←List.append_assoc,reflect_append]
    exact thick_join (by decide +kernel : thick 2 (reflect Q) 2 = true) ih

def tailWord (n : ℕ) := (L::opening) ++ (copies n ++ (middle ++ reflect (halfWord n)))

theorem family_shape (n : ℕ) : family n = U :: tailWord n := by
  rw [family,halfWord,P_shape,List.append_assoc]
  rfl

theorem family_corridor (n : ℕ) : Corridor 2 (tailWord n) :=
  thick_join (by decide +kernel : thick 2 (L::opening) 2 = true)
    (copies_join n (thick_join (by decide +kernel : thick 2 middle 2 = true) (reflected_half n)))

def exampleBand (n : ℕ) : Band := asBand (family_corridor n)
theorem family_encode (n : ℕ) : encode (exampleBand n).team = family n :=
  (band_encode (family_corridor n)).trans (family_shape n).symm

theorem example_size (n : ℕ) : Fintype.card (Band.Person (exampleBand n)) = 52+16*n := by
  rw [Band.card_people,exampleBand,band_size,←family_shape,family_len]

theorem example_ind (n : ℕ) : Indecomp (Band.Person (exampleBand n)) :=
  band_indecomp (family_corridor n)

end
end Balance
