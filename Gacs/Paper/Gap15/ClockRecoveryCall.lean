module

public import Finish.Plain
public import Gacs.Paper.Gap15.ClockRecoveryWatch
public import Gacs.Paper.S17.RecoveryCarry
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
public import Finish.Opening

/-! G · §17.2 → §20.2. In either interrupted long-clock branch a failed restoration contradicts service on its own actual recovery window. This is exactly the service used for the lower bound on a completed pair. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



variable {e : j.Pending}

theorem Passage.impossible (r : e.Passage w b u) (f : funded j.s)
    (d : e.Record e.v w v) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (debt : e.unresolved) (start : 3*j.s.high ≤ w)
    (service : (d.window room debt start).recovery) : False := by
  let q := d.window room debt start
  have old : seedAt j.s w ≤ q.u := le_self_add.trans (seed_date start).le
  have first := q.opening_of_capture d.word.1.1
  obtain ⟨i,c,mid⟩ := r.middle
  obtain ⟨k,on,t,early,late,bad⟩ := r.missed
  obtain ⟨s,hit,_,limit⟩ :=
    q.failure d.word.1.1 r.first r.close r.finish on early late bad
  have enough := RecoveryWindow.available (j:=j) s limit
  have safe : q.supported i (seedAt j.s w) s :=
    fun t h => ⟨(mid _ ⟨h.1,h.2.trans enough.le⟩).1.stored,(mid _ ⟨h.1,h.2.trans enough.le⟩).2⟩
  obtain ⟨_,_,g⟩ := q.summon rfl f first (seed_date start) c hit
    (enough.trans_le r.finish) safe
  have ok := q.advance_lit f c hit old limit r.finish
    (fun t h => (mid _ h).2) (service g)
  apply r.lost
  refine ⟨b+61000000*j.s.high,?_,le_rfl,?_,fun t h pre => (ok t h pre).plain⟩
  · apply (add_le_add_left r.close _).trans
    rw [add_assoc,show 36*j.s.high+j.s.high = 37*j.s.high by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  rw [add_assoc,← add_mul]
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans r.finish

end Stage.Pending

end
end Gacs.Paper.Frontier
