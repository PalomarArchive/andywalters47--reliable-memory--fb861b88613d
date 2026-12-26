module

public import Gacs.Paper.S17.CommonCell
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! G → F, Lemma 16.3. Two real attribution intervals with origins at different stamps overlap despite the shift by the exact decoder lookback. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

/-- The K interval on p.163 is measured in real time. Negative
dates, if any, are charged in full, never treated as extra observations. -/
def coveredDates (s : Level) (v t : Time) :=
  Set.Ioc ((v:ℝ) - Gap15.attribSpan s) ((t:ℝ) - Gap15.destruction s)

def missed (s : Level) (v : Time) (P : Time → Prop) : Set ℝ :=
  {u | u ∈ coveredDates s v v ∧ ¬(0 ≤ u ∧ P u.toNNReal)}

/-- This budget rounds up the p.165 estimate, reserving
two QH for the stamp shift and one QH of strict slack. -/
def allowance (s : Level) : ℝ := 597*(s.Q:ℝ)*s.high

def supported (s : Level) (v : Time) (P : Time → Prop) :=
  volume (missed s v P) ≤ ENNReal.ofReal (allowance s)

/-- A domain covering the whole colony at most dates
supplies the same bound for any one of its coordinates. -/
theorem supported.weaken {P R : Time → Prop} (k : supported s v P)
    (f : ∀ a, P a → R a) : supported s v R := by
  refine (measure_mono ?_).trans k
  rintro u ⟨e,no⟩
  exact ⟨e,fun yes => no ⟨yes.1,f _ yes.2⟩⟩

/-- With the actual p₁ the length of the common part is
strictly greater than the sum of both exception allowances. -/
theorem two_terms (short : t < v+Nineteen.lookback s) :
    ENNReal.ofReal (allowance s) + ENNReal.ofReal (allowance s) <
      volume (coveredDates s t v) := by
  have q : 0 < (s.Q:ℝ) := by exact_mod_cast (show 0 < s.Q by have := (stages s).1; omega)
  have h : 0 < (s.high:ℝ) := NNReal.coe_pos.mpr
    ((limits s).2.2.1.trans_le (limits s).2.2.2.1)
  have pos : 0 ≤ allowance s := by unfold allowance; positivity
  rw [coveredDates,Real.volume_Ioc,← ENNReal.ofReal_add pos pos]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg pos pos)).mpr
  have l : (t:ℝ) < (v:ℝ)+2*(s.Q:ℝ)*s.high := by
    have a := NNReal.coe_lt_coe.mpr short
    simpa only [Nineteen.lookback,Nat.cast_mul,NNReal.coe_add,NNReal.coe_natCast,
      Nat.cast_ofNat,NNReal.coe_mul,NNReal.coe_ofNat,Level.high] using a
  unfold allowance Gap15.attribSpan tau
  rw [show p₁ = 132 by decide]
  push_cast
  linarith [mul_pos q h]

/-- Two attributions at distinct switch dates
have a common nonnegative-history observation. No independence
or measurability assumption on their exception sets is used. -/
theorem shared_date {P R : Time → Prop} (left : supported s v P)
    (right : supported s t R) (later : v ≤ t) (short : t < v+Nineteen.lookback s) :
    ∃ a, P a ∧ R a := by
  by_contra no
  have sub : coveredDates s t v ⊆ missed s v P ∪ missed s t R := by
    rintro u ⟨lo,hi⟩
    have h := NNReal.coe_le_coe.mpr later
    by_cases a : 0 ≤ u ∧ P u.toNNReal
    · exact Or.inr ⟨⟨lo,hi.trans (sub_le_sub h le_rfl)⟩,
        fun b => no ⟨_,a.2,b.2⟩⟩
    exact Or.inl ⟨⟨lt_of_le_of_lt (sub_le_sub h le_rfl) lo,hi⟩,a⟩
  exact (two_terms short).not_ge ((measure_mono sub).trans
    ((measure_union_le _ _).trans (add_le_add left right)))

end
end Gacs.Paper.Frontier
