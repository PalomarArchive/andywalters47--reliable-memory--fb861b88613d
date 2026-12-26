module

public import Gacs.Paper.S10.Clear

/-! The local condition system of the robust medium in
Definition 10.8, on a common physical probability space.
Restoration uses the support correction of #3918. Computation
uses every real anchor including zero, in particular the
rational anchors used on p.106. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Rectangle Tests region Paths)

structure Rob (S D : Type) where
  L : Alphabet S D
  Tr : Input S → D
  B : ℕ
  width : 0 < B
  P : Period
  ε : ℝ
  ε' : ℝ
  noise : 0 ≤ ε ∧ ε ≤ 1
  bias : 0 ≤ ε' ∧ ε' ≤ 1/2
  rules : Rules L Tr

inductive Condition
  | restor (c : Point)
  | comp (i : Computation) (x : ℤ) (a : Time)

variable {S D : Type} (M : Rob S D) {Ω : Type} [MeasurableSpace Ω]
    (H : Ω → History ℤ S)

def Rob.size : Size := ⟨M.B,M.P.upper,M.width,NNReal.coe_pos.mpr
  (M.P.pos.trans_le M.P.ordered)⟩

def Rob.marks (w : Ω) := damage M.L.bad (H w)

def Rob.price : Condition → ℝ≥0∞
  | .restor _ => ENNReal.ofReal M.ε
  | .comp i _ _ => bound M.ε' i

def Rob.support : Condition → Rectangle
  | .restor c => window M.size c
  | .comp i x a => W M.B M.P.upper x a (wide i)

def Rob.event : Condition → Set Ω
  | .restor c => hits M.size (M.marks H) c
  | .comp i x a => {w | violation M.L M.Tr M.B M.P (H w) x a i}

structure Observable : Prop where
  restoration : Observations M.size (M.marks H)
  computation : ∀ i x a, MeasurableSet (M.event H (.comp i x a))

/-- Each price lies in the unit interval. -/
theorem Rob.unit (i) : M.price i ≤ 1 := by
  cases i with
  | restor => exact ENNReal.ofReal_le_one.mpr M.noise.2
  | comp i =>
    cases i <;> simp only [price,bound,zero_le,ENNReal.ofReal_le_one]
    linarith [M.bias.2]

/-- All computation tests have nonempty physical support. -/
theorem Rob.comp_nonempty (i : Computation) (x : ℤ) (a : Time) :
    (region (M.support (.comp i x a))).Nonempty := by
  have p := M.P.pos.trans_le M.P.ordered
  have v : 0 < 3*M.P.upper := mul_pos (by norm_num) p
  exact ⟨(x,a+3*M.P.upper),(in_W).mpr
    ⟨center_in M.width _ _,add_pos_of_nonneg_of_pos zero_le v,
      (lt_add_of_pos_right a v).trans_le le_self_add,le_rfl⟩⟩

def Rob.tests (o : Observable M H) : Tests Ω Condition where
  bound := M.price
  unit := M.unit
  event i V := if V = M.support i then M.event H i else ∅
  meas i V := by
    split
    · cases i with
      | restor c => exact o.restoration.measurable c
      | comp i x a => exact o.computation i x a
    · exact MeasurableSet.empty
  empty i V h := by
    split
    · rename_i e
      subst V
      cases i with
      | restor c =>
        exact Set.eq_empty_iff_forall_notMem.mpr fun w k =>
          (hit_nonempty (o.restoration.start w) k).ne_empty h
      | comp i x a => exact False.elim ((M.comp_nonempty i x a).ne_empty h)
    · rfl

variable {M H}

/-- The event at the natural rectangle and price is exactly
the stated robust test. Off that rectangle it is empty. -/
theorem specified (o : Observable M H) (i : Condition) :
    (M.tests H o).event i (M.support i) = M.event H i ∧
    (M.tests H o).bound i = M.price i := by simp [Rob.tests]

/-- It suffices to fund restoration and computation at their
prescribed locations. The proof must supply both. -/
theorem joint {q : ℕ} {M : Rob S D} {H : Paths q → History ℤ S} (o : Observable M H)
    {Q : Seven.Wide.Noise q} (r : restores Q M.size (M.marks H) (ENNReal.ofReal M.ε))
    (c : ∀ i x a, Seven.covers Q (region (M.support (.comp i x a)))
      (M.event H (.comp i x a)) (bound M.ε' i)) : Seven.paid Q (M.tests H o) := by
  intro i V
  simp only [Rob.tests]
  split
  · subst V
    cases i with
    | restor z => exact r z
    | comp i x a => exact c i x a
  · exact Seven.impossible _ _ _

end
end Gacs.Paper.Ten
