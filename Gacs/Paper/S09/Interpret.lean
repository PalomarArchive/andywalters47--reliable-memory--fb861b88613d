module

public import Gacs.Paper.S09.StandardRun
public import Gacs.Paper.S09.Branches

/-! The actual location and timing obligation from Theorem 9.2
on the elementary language so far. No existence of such an
Interpr is presumed. The execution lemma gives its consequence
on an arbitrary surrounding strip, using initialization (9.6)
with the endpoint and clearing correction of #4031. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Word Triple)
variable {q : ℕ}

def binaryLetter : Bool → Letter
  | false => .zero
  | true => .one

def letters (u : Bits) := u.map binaryLetter

def inputText (p : Bits) (P : Rules) (F : Params) (r : Triple q) :=
  letters (p ++ formInput P F r)

/-- The input in Theorem 9.2 is the actual concatenation
of the interpreter, complete description and three raw words
in order. Its arguments have no added separators. -/
theorem input_eq (p : Bits) (P : Rules) (F : Params) (r : Triple q) :
    inputText p P F r =
      letters p ++ letters (text P F) ++ letters (List.ofFn r.1) ++
        letters (List.ofFn r.2.1) ++ letters (List.ofFn r.2.2) := by
  simp [inputText,formInput,inputsOf,letters]

/-- The complete input, including Interpr, occupies exactly
one standard-alphabet cell per indicated bit. -/
theorem input_length (p : Bits) (P : Rules) (F : Params) (r : Triple q) :
    (inputText p P F r).length = p.length + (text P F).length + 3*q := by
  simp only [inputText,letters,List.length_map,List.length_append,input_size]
  omega

def workTime (c n q : ℕ) := c*(n+1)^2*q
def workSpace (c n q : ℕ) := c*(n+q+1)

def appears (M : Computer) (X : Text) (s t a : ℕ) (w : Word q) :=
  X.length < s ∧ 0 < a ∧ a+q ≤ s ∧
    ∀ i : Fin q, output M X s t ((a:ℤ) + i.val) = binaryLetter (w i)

/-- Output on a designated subinterval, with no condition on
the padding outside it, still persists at every later date. -/
theorem appears_later {M : Computer} {X : Text} {s t a : ℕ} {w : Word q}
    (h : appears M X s t a w) {t' : ℕ} (l : t ≤ t') : appears M X s t' a w := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun i => ?_⟩
  have ne : output M X s t (a+i.val) ≠ .star := by
    rw [h.2.2.2 i]
    cases w i <;> simp [binaryLetter]
  exact (unchanged M X s _ l ne).trans (h.2.2.2 i)

/-- Theorem 8.1 with guard #4031 also preserves the required
located result, with no restriction on the padding. -/
theorem appears_commutative (M : Computer) (X : Text) (s t a : ℕ) (w : Word q) :
    appears (computer M) X s t a w ↔ appears M X s t a w := by
  simp only [appears,computer_output]

def computes (M : Computer) (p : Bits) (P : Rules) (F : Params)
    (q c s a : ℕ) :=
  s ≤ workSpace c (text P F).length q ∧
    ∀ r : Triple q, appears M (inputText p P F r) s (workTime c (text P F).length q)
      a (runRules P F r)

/-- The same space, time and program work after passage
to the standard commutative computer, on precisely the same
input triples and at the same output location. -/
theorem computes_commutative (M : Computer) (p : Bits) (P : Rules) (F : Params)
    (q c s a : ℕ) :
    computes (computer M) p P F q c s a ↔ computes M p P F q c s a := by
  simp only [computes,appears_commutative]

def reset (k s : ℕ) (X : Text) (row : Config ℤ (Tape k)) : Config ℤ (Tape k) :=
  fun x => if 0 ≤ x ∧ x ≤ s then setup k X s x else row x

/-- The work strip may be reused on a completely arbitrary
old computation. If the stated program property holds for
the actual rule, applying Initialize and running the specified
number of cellular steps gives the right bits at Sim-output. -/
theorem interpret_strip {M : Computer} {p : Bits} {P : Rules} {F : Params} {c s a : ℕ}
    (h : computes M p P F q c s a) (r : Triple q) (t : ℕ)
    (enough : workTime c (text P F).length q ≤ t)
    (old : Config ℤ (Tape M.work)) (i : Fin q) :
    evolve M.Tr (reset M.work s (inputText p P F r) old) t (a+i.val) 1 =
      binaryLetter (runRules P F r i) := by
  have e := appears_later (h.2 r) enough
  have u := e.2.2.1
  have g := isolated M (inputText p P F r) s (reset _ s _ old)
    (fun x l r => ite_eq_left (And.intro l r)) t ((a:ℤ)+i.val) (by omega) (by omega)
  rw [g]
  exact e.2.2.2 i

/-- Clearing only the input in a fresh call cannot repair a
wrong predetermined Output bit. The monotonicity in 3.5
preserves it for every subsequent number of computer steps. -/
theorem stale_output (M : Computer) (old : Config ℤ (Tape M.work)) (x : ℤ)
    (fixed : old x 1 ≠ .star) (t : ℕ) : evolve M.Tr old t x 1 = old x 1 := by
  induction t with
  | zero => rfl
  | succ n ih =>
    let f := evolve M.Tr old n
    have ne : f x 1 ≠ .star := ne_of_eq_of_ne ih fixed
    exact ((monotone_iff M.Tr Output).mp M.standard.monotone
      (f (x-1)) (f x) (f (x+1)) 0 ne).trans ih

end
end Gacs.Paper.Nine
