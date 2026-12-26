module

public import Dry21.Edge
public import Gacs.Paper.Gap15.ClockArrival

/-! §16.4 to §20.2. A straddled start or late clock yields two
ordinary young dwells after the charged sweep. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15

theorem prior_timed (span : t ≤ clockDate s a n) (size : n*6+1 ≤ k) :
    priorPhase s a t k := by
  have ratio : 2*s.high ≤ 3*s.low := (limits s).2.2.2.2
  have per : s.high ≤ 6*(s.low/4) := by
    calc
      _ = (2*s.high)*(1/2) := by ring
      _ ≤ (3*s.low)*(1/2) := mul_le_mul_of_nonneg_right ratio zero_le
      _ = _ := by ring
  unfold priorPhase
  calc
    _ ≤ clockDate s a n+s.low/4 := add_le_add_left span _
    _ ≤ a+(n:Time)*(6*(s.low/4))+s.low/4 :=
      add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left per zero_le) _) _
    _ = a+((n*6+1:ℕ):Time)*(s.low/4) := by push_cast; ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) zero_le) _

def sweepCost (s : Level) := 100000*s.Q+2820+splitSpan s

theorem sweep_date (a : Time) :
    EarlyStrip.margin j (sweep j.s a)+(splitSpan j.s:Time)*j.s.high =
      clockDate j.s a (sweepCost j.s) := by
  unfold sweepCost
  rw [← clockDate_add,← clockDate_add,Nat.cast_ofNat]
  rfl

theorem swept (f : funded j.s) (strip : j.Intact o a b)
    (initial : ∀ i < j.s.Q, edgeAge (5002*j.s.Q) (stateRow j.r j.h o a i).age)
    (hi : t ≤ b) (late : clockDate j.s a (sweepCost j.s) < t)
    (soon : t ≤ clockDate j.s a (sweepCost j.s+8)) (on : n < j.s.Q) :
    (stateRow j.r j.h o t n).age.val < newRange j.s := by
  have base := j.sweep_base f strip initial
  rw [← j.sweep_date] at late
  have lo : sweep j.s a ≤ t := le_self_add.trans (le_self_add.trans late.le)
  have row := strip.held t ⟨le_self_add.trans lo,hi⟩
  by_contra! bad
  apply late.not_ge
  apply strip.laterBound le_self_add base lo hi (x:=Nineteen.place j.s o n)
  refine ⟨j.cohort_resident row on,Or.inr (row.2 n on).2,?_⟩
  simp only [age,zero_mul,add_zero]
  change priorPhase j.s a t (stateRow j.r j.h o t n).age.val
  apply prior_timed soon
  have := (stages j.s).1
  unfold sweepCost splitSpan
  unfold newRange at bad
  omega

theorem no_straddle (row : Nineteen.cohort j.r j.h o t)
    (low : ∀ i < j.s.Q, (stateRow j.r j.h o t i).age.val < j.s.U-1) :
    members j.r j.h o t := by
  refine ⟨row.1,⟨row.1.1,?_⟩,row.2⟩
  intro i g
  rcases (row.1.1.2 _ g).2.2.1 with m|m
  · exact m.1
  rcases m.crossing with h|h
  · exact ((low _ g).ne h.2.2).elim
  exact ((low i (Nat.lt_of_succ_lt g)).ne h.2.2).elim

def warmStart (o : ℤ) (a : Time) :=
  ∀ t ∈ Set.Icc a (a+2*j.s.high),
    members j.r j.h o t ∧ j.openAge o (j.s.Q/2) t

theorem dry_restart (room : Lift21.wideEnough ≤ j.s.plan.R)
    (f : funded j.s) (strip : j.Intact o a b)
    (initial : ∀ i < j.s.Q, edgeAge (5002*j.s.Q) (stateRow j.r j.h o a i).age)
    (time : clockDate j.s a (sweepCost j.s+8) ≤ b) :
    j.warmStart o (clockDate j.s a (sweepCost j.s+4)) := by
  intro t d
  have late : clockDate j.s a (sweepCost j.s) < t := by
    have step : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    apply lt_of_lt_of_le _ d.1
    rw [← clockDate_add]
    exact lt_add_of_pos_right _ (by positivity)
  have soon : t ≤ clockDate j.s a (sweepCost j.s+8) := by
    apply le_trans d.2
    rw [← clockDate_add,← clockDate_add,add_assoc]
    exact add_le_add_right (by
      rw [Nat.cast_ofNat,Nat.cast_ofNat,← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have row := strip.held t ⟨le_self_add.trans late.le,soon.trans time⟩
  have small (i : ℕ) (hi : i < j.s.Q) :=
    j.swept f strip initial (soon.trans time) late soon hi
  have space := split_room _ room
  have := (stages j.s).1
  constructor
  · apply j.no_straddle row
    intro i hi
    have h := small i hi
    unfold newRange at space h
    omega
  have h := small (j.s.Q/2) (by omega)
  unfold openAge
  unfold newRange at space h
  omega

/-- All pitch guards follow from the dry strip and one intact row. -/
theorem dry_intact (dry : j.clearBand o u b)
    (held : ∀ t ∈ Set.Icc u b, Nineteen.cohort j.r j.h o t)
    (early : u+j.s.high ≤ a) (late : a ≤ b) : j.Intact o a b := by
  have start := le_self_add.trans early
  refine ⟨fun z r t l h => dry z r t (start.trans_lt l) h,?_,
    fun t d => held _ ⟨start.trans d.1,d.2⟩⟩
  intro k on t date
  apply Fourteen.cover
  rintro w lo hi ⟨z,loc,bad⟩
  have lb : u < w+3*j.s.high := by
    change t < w+4*j.s.high at lo
    rw [show w+4*j.s.high = w+3*j.s.high+j.s.high by ring] at lo
    exact lt_of_add_lt_add_right ((early.trans date.1).trans_lt lo)
  exact dry z (j.within_arm (j.cohort_resident (held a ⟨start,late⟩) on) loc)
    w lb (hi.trans (add_le_add_left date.2 _)) bad

end Stage
end
end Gacs.Paper.Frontier

