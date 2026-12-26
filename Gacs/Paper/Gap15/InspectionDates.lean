module

public import Gacs.Paper.Gap15.TwoInspections

/-! G → F. Choose one common clear interval without assuming a date or a location for the damage. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

/-- A pair of candidate intervals fits into one backward
inspection including the entire gap between the two stamps. -/
theorem both_fit (s : Level) :
    300000000000*s.high + (Nineteen.lookback s:Time) ≤ reachSpan s := by
  have q := reach_modulus s
  have d : 300000000000 + 2*s.Q ≤ 10000000*s.Q := by omega
  calc
    _ = ((300000000000+2*s.Q:ℕ):Time)*s.high := by
      unfold Nineteen.lookback Level.high; push_cast; ring
    _ ≤ ((10000000*s.Q:ℕ):Time)*s.high := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d) zero_le
    _ = _ := by unfold reachSpan; push_cast; ring

def Overlap.quietTime (e : Overlap r h) (a c : Time) :=
  ∀ z t, e.inBand z t → a < t+5*s.high → t ≤ c+3*s.high → h z t ∉ L.L.bad

/-- The time diameter is 15H. The guard margins are included
on both ends, so a single island cannot contaminate both intervals. -/
theorem OneIsland.dates {e : Overlap r h} (one : OneIsland e)
    (old : 300000000002*s.high ≤ e.old) :
    ∃ a c : Time, 2*s.high ≤ a ∧ a+100000000000*s.high ≤ c ∧ c ≤ e.old ∧
      e.later ≤ a+reachSpan s ∧ e.quietTime a c := by
  have room : 300000000000*s.high ≤ e.old :=
    (mul_le_mul_of_nonneg_right (by norm_num : (300000000000:Time) ≤ 300000000002) zero_le).trans old
  obtain ⟨a,h⟩ := exists_add_of_le room
  rw [add_comm] at h
  have hr : 2*s.high ≤ a := by
    rw [h,show (300000000002:Time) = 2+300000000000 by norm_num,add_mul] at old
    exact le_of_add_le_add_right old
  have length : e.later ≤ a+reachSpan s := by
    refine (e.before.trans e.recent.le).trans ?_
    rw [h,add_assoc]
    exact add_le_add_right (both_fit s) _
  by_cases clear : e.quietTime a (a+100000000000*s.high)
  · refine ⟨a,_,hr,le_rfl,?_,length,clear⟩
    rw [h];gcongr;norm_num
  unfold Overlap.quietTime at clear
  push Not at clear
  obtain ⟨z,t,entry,_,early,bad⟩ := clear
  refine ⟨a+200000000000*s.high,e.old,hr.trans le_self_add,?_,le_rfl,
    length.trans (add_le_add_left le_self_add _),?_⟩
  · rw [h]; exact le_of_eq (by ring)
  intro x v entry' late _ bad'
  have bound := (one.close z t x v entry bad entry' bad').2.1
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
    NNReal.coe_ofNat,NNReal.coe_zero] at pos early late
  linarith

/-- The recent portion of each tested band is contained in
the damage comparison, even with the backwards guard margin. -/
theorem inspection_time (cost : b ≤ a+reachSpan s) (recent : a < t+5*s.high) :
    b < t+Gap15.attribSpan s := by
  have bound := inside_full s
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
    NNReal.coe_ofNat,NNReal.coe_zero] at pos bound cost recent ⊢
  linarith

end
end Gacs.Paper.Frontier
