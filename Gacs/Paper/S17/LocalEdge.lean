module

public import Gacs.Paper.S17.AfterAbsence
public import Gacs.Paper.S17.Disputed

/-! G → §16.1 and §15.17. Price remaining counterevents entirely in terms of exposed members. Retain grant paths and distinguish any prior clock payment. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- The same missing member pitch either already has
the prepaid margin or comes with a real joined walk and a
near-cut physical member at its anchor. -/
def residual {p : Design} {d : ℝ} (j : Stage p d) (o : ℤ) (i : ℕ) (a t b : Time)
    (m : ℕ) := ¬atIndex j.r j.h o i t ∧
      (anchored j.A a o (Nineteen.place j.s o i) t b m ∨
        ∃ e : Pursuit j.A o (Nineteen.place j.s o i) a t b,
          ¬away (atCell j.A ⟨e.root.x,t⟩) (m+e.k))

/-- A provisional absence with no member exposure certificate. -/
def initialEdge {p : Design} {d : ℝ} (j : Stage p d)
    (o : ℤ) (i : ℕ) (a b : Time) (m : ℕ) : Set ℝ := {w | w ∈ dates j.s a ∧
  ¬atIndex j.r j.h o i w.toNNReal ∧
  decision j.A a o (Nineteen.place j.s o i) w.toNNReal b m ∧
  ¬residual j o i a w.toNNReal b m}

/-- Every set with no two points a full delayed search apart
is covered by one 44 Q upper-dwell band. -/
theorem bill_initial {E : Set ℝ} (width : ∀ u ∈ E, ∀ v ∈ E, u+spanCost s 22 > v) :
    volume E ≤ ENNReal.ofReal (44*(s.Q:ℝ)*s.high) := by
  rcases E.eq_empty_or_nonempty with eq|⟨w,p⟩
  · simp [eq]
  have small : E ⊆ Set.Ioo (w-spanCost s 22) (w+spanCost s 22) := by
    intro z k
    exact ⟨sub_lt_iff_lt_add.mpr (width z k w p),width w p z k⟩
  refine (measure_mono small).trans ?_
  rw [Real.volume_Ioo]
  apply ENNReal.ofReal_le_ofReal
  unfold spanCost
  push_cast
  exact le_of_eq (by ring)

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- After the budget for the nonmember service interval, every
miss leads to a true member in physical contact with the gap. -/
theorem first_band (f : Gap15.funded j.s) {o : ℤ} {i : ℕ}
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b) (inside : i < j.s.Q)
    (beg : a+spanCost j.s 9999997 ≤ b)
    (m : ℕ) : volume (initialEdge j o i a b m) ≤ ENNReal.ofReal (44*(j.s.Q:ℝ)*j.s.high) := by
  apply bill_initial
  rintro u ⟨d₀,miss,_⟩ v ⟨d₁,miss₁,now,none⟩
  have l : 0 ≤ u := (by positivity : 0 ≤ (a:ℝ)+spanCost j.s 3200000).trans d₀.1.le
  by_contra! late
  have time : u.toNNReal+spanCost j.s 22 ≤ v.toNNReal := by
    rw [←NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ l]
    exact late.trans (Real.le_coe_toNNReal v)
  apply none
  refine ⟨miss₁,?_⟩
  rcases now with already|⟨w,k,chain⟩
  · exact Or.inl already
  obtain ⟨e,_,_,cut⟩ := j.pursuit f g (within_dates d₁ beg).1 inside
    (le_self_add.trans_lt (time_for_old d₀)) time miss miss₁ chain
  exact Or.inr ⟨e,cut⟩

end Stage

/-- The two 44 Q bills and the donor reads cost strictly less
than 89 Q upper dwells. -/
theorem reserve_edge (s : Level) (a : Time) :
    ENNReal.ofReal (2*((s.Q:ℝ)*s.high/25)) +
        ENNReal.ofReal (44*(s.Q:ℝ)*s.high) + ENNReal.ofReal (44*(s.Q:ℝ)*s.high) +
        ENNReal.ofReal (1108*(s.Q:ℝ)*s.high) < volume (dates s a) := by
  have q : 0 < (s.Q:ℝ) := by exact_mod_cast (show 0 < s.Q by have := (stages s).1; omega)
  have hh : 0 < (s.high:ℝ) := NNReal.coe_pos.mpr ((limits s).2.2.1.trans_le (limits s).2.2.2.1)
  rw [dates,Real.volume_Ioc]
  repeat rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  unfold spanCost
  push_cast
  linarith [mul_pos q hh]

end
end Gacs.Paper.Frontier
