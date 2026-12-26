module

public import Gacs.Paper.Frontier.WorkBandPacked
public import Gacs.Paper.Uniform.LiveRelay23
public import Gacs.Paper.S17.ClockRead

/-! §18. The physical cells of one stage as a relay column. Only the timing half of
the contract is proved here: the reads, and the spacing of the calls of an occupied
cell. The survey and the lane law are separate obligations. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Column23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot
set_option maxRecDepth 4600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {lo hi u t : Time}

/-- The triple a cell sees at a date. -/
def seenAt (x : ℤ) (t : Time) :=
  Live.ports (Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x t)) View.card

/-- The stage's own cells, clocks and memories. -/
def column (ratio : 2*j.A.M.P.upper ≤ 3*j.A.M.P.lower) : Relay23.Column where
  S := j.L.S
  s := j.s
  h := j.h
  low := j.A.M.P.lower
  high := j.A.M.P.upper
  pos := j.A.M.P.pos.trans_le j.A.M.P.ordered
  ratio := ratio
  finite := j.ground.regular.finite
  right := j.ground.regular.right
  bank := Caller.bank a.frame j.n
  view := seenAt a j

variable {ratio : 2*j.A.M.P.upper ≤ 3*j.A.M.P.lower}

theorem reading (r : PhysicalRead j.A x u t) : Relay23.Reading (column a j ratio) x u t :=
  ⟨r.before,r.short,r.held,r.stable⟩

/-- Every occupied tested cell keeps the relay's timing. -/
theorem run (r : MemberRun j.A x lo hi) : Relay23.Run (column a j ratio) x lo hi where
  previous := by
    intro t low high sw
    obtain ⟨y,_,before,lag,z,_⟩ := Fourteen.recent_switch low high sw r.run
    obtain ⟨q,hit,prev,last⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt before) sw
    exact ⟨q,hit,prev,lag.trans (add_le_add_left (last y before z) _)⟩
  latest := by
    intro t low high
    have x := r.run
    have y : Fourteen.up j.M j.h _ t :=
      fun u ut tu => x.occupied u (le_of_add_le_add_right (low.trans tu)) (ut.trans high)
    have z : Fourteen.observed j.M j.h _ t :=
      fun u ut tu => x.checks u (le_of_add_le_add_right (low.trans tu.le)) (ut.trans high)
    exact Fourteen.last_switch x.passed y z (le_add_self.trans low)
  separated_calls := fun l e k c f => r.separated_calls l e k c f

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Column23
