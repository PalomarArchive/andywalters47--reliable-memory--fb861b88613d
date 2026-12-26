module

public import Gacs.Paper.S17.RepeatPitch

/-! G →16.1. Charge old-stock failures on the real decoder calendar. No measurement of individual trajectories is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- Every set with no two points a full service interval apart
is contained in the indicated window around any one of them. -/
theorem bill_pair {E : Set ℝ} (width : ∀ u ∈ E, ∀ v ∈ E, u+spanCost s 11 > v) :
    volume E ≤ ENNReal.ofReal (22*(s.Q:ℝ)*s.high) := by
  rcases E.eq_empty_or_nonempty with eq|⟨w,p⟩
  · simp [eq]
  have small : E ⊆ Set.Ioo (w-spanCost s 11) (w+spanCost s 11) := by
    intro z k
    exact ⟨sub_lt_iff_lt_add.mpr (width z k w p),width w p z k⟩
  refine (measure_mono small).trans ?_
  rw [Real.volume_Ioo]
  apply ENNReal.ofReal_le_ofReal
  unfold spanCost
  push_cast
  exact le_of_eq (by ring)

/-- A missed pitch producing neither an anchored exposure nor
a near period-reset member. -/
def shortMiss {p : Design} {d : ℝ} (j : Stage p d)
    (o : ℤ) (i : ℕ) (a b : Time) (m : ℕ) : Set ℝ := {w | w ∈ dates j.s a ∧
  ¬atIndex j.r j.h o i w.toNNReal ∧
  decision j.A a o (Nineteen.place j.s o i) w.toNNReal b m ∧
  ¬witnessed j.A a o (Nineteen.place j.s o i) w.toNNReal b m}

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- All misses of this kind fit in a single short time band.
The universal quantifier covers arbitrary actual noise histories. -/
theorem one_band (f : Gap15.funded j.s) {o : ℤ} {i : ℕ}
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b) (inside : i < j.s.Q)
    (m : ℕ) : volume (shortMiss j o i a b m) ≤ ENNReal.ofReal (22*(j.s.Q:ℝ)*j.s.high) := by
  apply bill_pair
  rintro u ⟨d₀,miss,_⟩ v ⟨_,_,now,none⟩
  have l : 0 ≤ u := (by positivity : 0 ≤ (a:ℝ)+spanCost j.s 3200000).trans d₀.1.le
  by_contra! late
  have time : u.toNNReal+spanCost j.s 11 ≤ v.toNNReal := by
    rw [←NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ l]
    exact late.trans (Real.le_coe_toNNReal v)
  exact none (j.twice f g inside (le_self_add.trans_lt (time_for_old d₀)) time miss now)

end Stage

/-- Both short bands together with interrupted receipts still
leave over 1,152 Q upper dwells in the common inspection band. -/
theorem another_date (s : Level) (a : Time) :
    ENNReal.ofReal (2*((s.Q:ℝ)*s.high/25)) +
        ENNReal.ofReal (22*(s.Q:ℝ)*s.high) + ENNReal.ofReal (22*(s.Q:ℝ)*s.high) +
        ENNReal.ofReal (1152*(s.Q:ℝ)*s.high) < volume (dates s a) := by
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
