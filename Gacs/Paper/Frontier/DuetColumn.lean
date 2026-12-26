module

public import Gacs.Paper.Frontier.DuetShieldGoal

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

variable {s : Six.Schedule (completed e).window} {d f : ℕ}

/-- The same physical member survives, even between two dry rechecks. -/
structure Column (e : j.Task) (s : Six.Schedule (completed e).window) (i : ℕ) : Prop where
  on : i < j.s.Q
  first : members j.r j.h e.x e.u
  run : Curtain.carries (completed e).window i e.u s.summit

theorem Column.warm (c : Column e s i) (date : t ∈ Set.Ico e.u s.summit)
    (hot : enter j.s ≤ heightAt j e.x i t) : j.pinTime e.u Twelve.reach ≤ t := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have warm : EarlyStrip.margin j e.u < t := by
    by_contra! cold
    have drift : heightAt j e.x i t ≤ heightAt j e.x i e.u + 2*2820+2 :=
      j.body_drift (n:=2820) (c.run.1.during le_rfl date.1 date.2.le)
        (by rw [Nat.cast_ofNat];exact cold)
        (fun w m => c.run.2.1 w ⟨m.1,m.2.trans_lt date.2⟩)
    have inside : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
    have on := c.on
    have dist := pitch_distance (s:=j.s) (n:=j.s.Q) c.first.2.1 inside i on (by omega) (by omega)
    have smallAge : heightAt j e.x s.pivot e.u + 4223 ≤ j.s.Q := s.above.start
    have ⟨size,_⟩ := stages j.s
    have := compute j.s room
    change (stateRow j.r j.h e.x e.u s.pivot).age.val + 4223 ≤ j.s.Q at smallAge
    change heightAt j e.x i t ≤ (stateRow j.r j.h e.x e.u i).age.val + _ + _ at drift
    unfold enter at hot
    omega
  refine le_trans ?_ warm.le
  rw [Stage.pin_cost]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem Column.mono (c : Column e s i) (date : t ∈ Set.Ico e.u s.summit)
    (hot : enter j.s ≤ heightAt j e.x i t) (tv : t ≤ v) (endAt : v ≤ s.summit) :
    heightAt j e.x i t ≤ heightAt j e.x i v :=
  Curtain.clock c.run (c.warm date hot) tv endAt

theorem Column.position (c : Column e s i) (date : t ∈ Set.Ico e.u s.summit) :
    (j.cell (j.h (point j e.x i) t)).2.core.val.addr.val = i :=
  Curtain.atPitch (e:=(completed e).window) (Gap15.affordable (s:=j.s) ((show 400000000 ≤ 2*SelfOrg.cost by decide).trans
    (Assembly.receiver.large g))) c.run c.first c.on ⟨date.1,date.2.le⟩


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

