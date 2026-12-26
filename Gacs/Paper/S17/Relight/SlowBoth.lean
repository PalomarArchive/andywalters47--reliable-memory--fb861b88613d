module

public import Gacs.Paper.S17.Relight.SlowStep
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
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

/-! §17.2. Two inward fronts with no requirement on the direction of birth. -/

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
variable {e : j.RecoveryWindow}



namespace Slow
variable {r : Rims j.s} {u w z : Time} {dir : Bool}


/-- One marking and clearance allowance per pitch. -/
def date (j : Stage p d) (a : Time) (n : ℕ) :=
  a+(n:Time)*(3200300*j.s.high)

theorem tick (j : Stage p d) (a : Time) (n : ℕ) :
    date j a (n+1) = date j a n + 3200300*j.s.high := by
  simp [date,Nat.cast_succ,add_mul,add_assoc]

variable (h : StripOn j x r a b)
include h

/-- After n intervals both n-pitch bands have members. This allows
creations on either side and changes in the middle at any time. -/
theorem StripOn.inward (f : funded j.s) (l : 0 < r.L) (right : r.R < j.s.Q)
    (n : ℕ) (room : date j a n ≤ b) (on : k < j.s.Q)
    (reach : k < r.L+n ∨ r.R ≤ k+n) :
    member j.A (Seventeen.baseAt j.A x k) (date j a n) := by
  induction n generalizing k with
  | zero =>
    simpa only [date,Nat.cast_zero,zero_mul,add_zero] using h.outside k on reach
  | succ n ih =>
    rw [tick] at room ⊢
    have time := le_self_add.trans room
    by_cases far : k < r.L ∨ r.R ≤ k
    · exact h.stay.stays k on a le_rfl (le_self_add.trans time)
        (h.outside k on far) _ (le_self_add.trans le_self_add) room
    rcases reach with reach|reach
    · obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact h.advance (dir:=true) f (k:=w) (by omega) on
        (by omega) (by omega) (forward_site ..) le_self_add room (ih time (by omega) (.inl (by omega)))
    exact h.advance (dir:=false) f (k:=k+1) (by omega) (Nat.succ_pos k)
      (by omega) (by omega) (prior_site ..) le_self_add room (ih time (by omega) (.inr (by omega)))

/-- At most eleven pitches to the closer outside member, including
the central pitch of the widest opening. -/
theorem StripOn.filled (f : funded j.s) (l : 0 < r.L) (right : r.R < j.s.Q)
    (room : date j a 11 ≤ b) : ∀ k < j.s.Q,
      MemberRun j.A (Seventeen.baseAt j.A x k) (date j a 11) b := by
  have width : r.length ≤ 21 := r.middle l right
  unfold Rims.length at width
  intro k on
  exact retained_run h.stay h.safe.checks on le_self_add room le_rfl
    (h.inward f l right 11 room on (by omega))

end Slow
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
