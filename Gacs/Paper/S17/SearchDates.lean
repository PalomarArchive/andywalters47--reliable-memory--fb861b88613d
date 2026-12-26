module

public import Gacs.Paper.S17.InteriorSample

/-! G → 16.1 step 3. Reserve both actual backward and forward areas and the observation dates for two displaced stamps. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus

/-- The opening date and both sample endpoints use the lower
upper-dwell clock. The two bodies are allowed to be shifted by
the full §19.5 decoder lookback. -/
def spanCost (s : Level) (n : ℕ) : Time := n*(s.Q:Time)*s.high

def dates (s : Level) (a : Time) :=
  Set.Ioc ((a:ℝ)+spanCost s 3200000) ((a:ℝ)+spanCost s 3201197)

/-- At most 3,200,000 Q upper dwells are needed for one
complete bidirectional-opening half, down to the smallest Q. -/
theorem room_split (s : Level) :
    Gap15.splitDuration s ≤ spanCost s 3200000 ∧ s.high ≤ spanCost s 3200000 := by
  have k := reach_modulus s
  have n : Gap15.splitCharge ≤ 3200000*s.Q := by
    rw [show Gap15.splitCharge = 138229266560 by decide]
    omega
  have b : 1 ≤ 3200000*s.Q := by omega
  constructor
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast n) zero_le
  exact (one_mul s.high).symm.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b) zero_le)

/-- Provide the start for each lower trace, keeping two
upper dwells of warmup and a full 6,700,000 Q upper dwells
of running time after the last possible observation. -/
theorem search_range (early : 2*s.high + spanCost s 9999997 ≤ v)
    (shift : b < v+Nineteen.lookback s) :
    ∃ a, 2*s.high ≤ a ∧ v = a+spanCost s 9999997 ∧ b ≤ a+reachSpan s := by
  obtain ⟨a,e⟩ := exists_add_of_le (le_add_self.trans early : spanCost s 9999997 ≤ v)
  rw [add_comm] at e
  refine ⟨a,le_of_add_le_add_right (early.trans e.le),e,shift.le.trans ?_⟩
  rw [e,add_assoc]
  apply add_le_add_right
  have p : 0 ≤ (s.Q:ℝ)*s.high := by positivity
  unfold spanCost Nineteen.lookback reachSpan
  rw [← NNReal.coe_le_coe]
  push_cast
  unfold Level.high at p ⊢
  push_cast at p ⊢
  linarith

/-- The sample sits more than the full corrected split time
away from both ends, with explicit remaining search time. -/
theorem within_dates {w : ℝ} (k : w ∈ dates s a)
    (end' : a+spanCost s 9999997 ≤ b) :
    Internal s a w.toNNReal b ∧ w.toNNReal+spanCost s 6700000 ≤ b := by
  obtain ⟨l,u⟩ := k
  have lo : 0 ≤ w := (by positivity : 0 ≤ (a:ℝ)+spanCost s 3200000).trans l.le
  have start : a+spanCost s 3200000 < w.toNNReal := by
    rwa [← NNReal.coe_lt_coe,Real.coe_toNNReal _ lo,NNReal.coe_add]
  have enough : w.toNNReal+spanCost s 6700000 ≤ b := by
    refine le_trans ?_ end'
    rw [← NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ lo,NNReal.coe_add]
    have p : 0 ≤ (s.Q:ℝ)*s.high := by positivity
    unfold spanCost at u ⊢
    push_cast at u ⊢
    linarith
  have z := room_split s
  have rel : spanCost s 3200000 ≤ spanCost s 6700000 := by unfold spanCost; gcongr; norm_num
  exact ⟨⟨lt_of_le_of_lt (add_le_add_right z.2 _) start,(add_le_add_right z.1 _).trans start.le,
    (add_le_add_right (z.1.trans rel) _).trans enough⟩,enough⟩

/-- Neither the donor-read exclusions nor two additional
§16.3 exception allowances can cover all available dates. -/
theorem room_receipts (s : Level) (a : Time) :
    ENNReal.ofReal (2*((s.Q:ℝ)*s.high/25)+2*allowance s) < volume (dates s a) := by
  have p : 0 < (s.Q:ℝ)*s.high := by
    have q : 0 < (s.Q:ℝ) := by exact_mod_cast (show 0 < s.Q by have := (stages s).1; omega)
    have h : 0 < (s.high:ℝ) := NNReal.coe_pos.mpr
      ((limits s).2.2.1.trans_le (limits s).2.2.2.1)
    exact mul_pos q h
  rw [dates,Real.volume_Ioc]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by unfold allowance; positivity)).mpr
  unfold allowance spanCost
  push_cast
  linarith

end
end Gacs.Paper.Frontier
