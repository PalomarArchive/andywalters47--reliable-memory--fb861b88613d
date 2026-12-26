module

public import Gacs.Paper.S17.ShoulderStart
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! §17.2 → §20.2. Expose the actual history prefix only in the one call that needs service. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- The paid local service is required only on the histories
where an earlier settled and still young row was actually reached.
This exposes a previously unused prefix of the same proof. -/
structure Incident (i : ℕ) (v a b : Time) : Prop where
  core : Core j.s i
  hit : e.impact v
  land : e.Landing i v a b
  first : e.Opening
  room : v+60000000*j.s.high < e.v
  prefixRow : e.u < b → e.previous b
  tests : j.pitchGuard e.y (v+20*j.s.high) (v+60000000*j.s.high)
  segment : ∀ w ∈ Set.Icc a (v+60000000*j.s.high),
    j.StripOn e.y i 100000000 w ∧ j.belowAtOn e.y i w

/-- The landing starts two dwells before the window or 22 dwells before the strike. -/
theorem Landing.dates {e : j.RecoveryWindow} {i : ℕ} {v a b : Time} (q : e.Landing i v a b) :
    a+2*j.s.high = e.u ∨ a+22*j.s.high = v := by
  rcases q.choice with h|h
  · exact .inl (q.near.trans h)
  right
  rw [←h,←q.near,add_assoc,←add_mul]
  norm_num

/-- Every active test at pitch k uses exactly the wider
five-body test window of §10.16. Retain its fractional edges. -/
def scar (k : ℕ) :=
  ∃ y u, hitAt j.s j.L j.h e.y e.a false y u ∧
    y ∈ Ten.I j.s.B (Nineteen.place j.s e.y k) true

/-- Outside a window of at most 42 pitches around the strike every site is a member up to r, from two dwells
before the start of the window or from 22 dwells before the strike. -/
def framed (v r : Time) : Prop :=
  ∃ R : Rims j.s, (∀ k < j.s.Q, k < R.L ∨ R.R ≤ k → ¬e.scar k) ∧
    ∃ a, (a+2*j.s.high = e.u ∨ a+22*j.s.high = v) ∧ ∀ k < j.s.Q, k < R.L ∨ R.R ≤ k →
      ∀ w ∈ Set.Icc a r, member j.A (Nineteen.place j.s e.y k) w

/-- An addressed member of the clearance date is a member up to r. -/
def settledBy (v r : Time) : Prop :=
  ∀ k < j.s.Q, member j.A (Nineteen.place j.s e.y k) (v+51190*j.s.high) →
    (stateRow j.r j.h e.y (v+51190*j.s.high) k).addr.val = (k:ℤ) →
    ∀ w ∈ Set.Icc (v+51190*j.s.high) r, member j.A (Nineteen.place j.s e.y k) w

/-- Two whole dwells soon after the strike, and what is known of the sites outside the opening until then. -/
def lit (v : Time) :=
  ∃ r, v+200*j.s.high ≤ r ∧ r+2*j.s.high ≤ v+60000000*j.s.high ∧
    (∀ w ∈ Set.Ico r (r+2*j.s.high), wholeOn j.r j.h e.y w) ∧ (e.framed v r ∨ e.settledBy v r)

/-- A two-dwell recovery for these incidents suffices even when
the final threatened clock lies much later. -/
theorem after_incident {u : Time}
    (back : e.Incident i v a b → e.lit v)
    (first : e.Opening)
    (f : funded j.s) (c : Core j.s i)
    (origin : u+2*j.s.high = e.u)
    (shield : j.cleanStrip e.y i 1000000000 u e.v)
    (hit : e.impact v) (q : e.Landing i v a b)
    (late : v+60000000*j.s.high < t) (stop : t ≤ e.v)
    (early : ∀ w ∈ Set.Ico e.u t, j.belowAtOn e.y i w) (still : Shift.back = 0 := by rfl) :
    j.fullReading e.y i t := by
  let endAt := v+60000000*j.s.high
  have room : endAt < e.v := late.trans_le stop
  have safe := e.after_impact hit le_rfl room.le
  have segment := q.survives f c origin shield
    ⟨q.drySide.le.trans le_self_add,room.le⟩ le_rfl
    (fun w h => early w ⟨h.1,h.2.trans late⟩)
  have prior (w : Time) (g : w ∈ Set.Icc a endAt) : j.belowAtOn e.y i w := by
    rcases le_total w b with l|l
    · exact (q.base w ⟨g.1,l⟩).2
    exact early w ⟨q.starts.trans l,g.2.trans_lt late⟩
  obtain ⟨r,start,past,whole,_⟩ :=
    back ⟨c,hit,q,first,room,
      e.pre_hit f c first hit q (q.drySide.le.trans (le_self_add.trans room.le))
        (fun w l => early w ⟨l.1,l.2.trans (q.drySide.trans_le (le_self_add.trans late.le))⟩),
      safe,fun w h => ⟨(segment w h).1,prior w h⟩⟩
  have start := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (20:Time) ≤ 200) zero_le) v).trans start
  have ur := hit.1.le.trans (le_self_add.trans start)
  exact continue_full f c (fun w h l => (whole w ⟨h.1,l⟩).still still) (e.after_impact hit start stop)
    (past.trans late.le) (fun w g => early w ⟨ur.trans g.1,g.2⟩)

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
