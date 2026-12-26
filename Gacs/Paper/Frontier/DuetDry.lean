module

public import Gacs.Paper.Frontier.DuetArrivalGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

/-- A direct hit before capture is too old to make this first
round unsafe. The protected pitch must first traverse the opening ages. -/
theorem dryFirst : DryFirst := by
  intro g j e s later
  rintro ⟨w,hit,upper,lower⟩
  have old : w ≤ e.u := le_of_not_gt fun h => (later w ⟨h,hit⟩).not_ge upper
  let band := (s.compute 0).left
  have close : s.ca 0 ≤ e.u+60000000*j.s.high := lower.trans (add_le_add_left old _)
  have drift := j.body_drift (n:=60000000)
    (s.above.life.during le_rfl band.lo.le band.hi.le)
    (by rw [Nat.cast_ofNat]; exact close)
    (fun u l => (s.above.measured u ⟨l.1,l.2.trans band.hi.le⟩).2.1)
  change heightAt j e.x s.pivot (s.ca 0) ≤ heightAt j e.x s.pivot e.u + 2*60000000+2 at drift
  have start : heightAt j e.x s.pivot e.u + 4223 ≤ j.s.Q := s.above.start
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have gate : heightAt j e.x s.pivot (s.ca 0) = beginRound j.s 0 := band.age
  have := (roundRange j.s 0 room).1
  have size := (stages j.s).1
  have mass := compute j.s room
  omega

#print axioms dryFirst

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

