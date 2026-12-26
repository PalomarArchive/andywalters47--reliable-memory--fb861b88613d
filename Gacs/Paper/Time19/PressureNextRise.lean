module

public import Gacs.Paper.Time19.PressureCenterNext

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem nextRise : NextRise := by
  intro seed g e c b ok k mid a early st after
  have atB := ok.clear.stay seed ok.cap st early le_rfl
  have low := (st.phase seed (ok.before early)).2
  obtain ⟨v,vb,sw,live,age,count⟩ :=
    meter seed g e c b ok k mid atB _ ((Nat.zero_le _).trans_lt low) after.le
  have av : a < v := by
    by_contra! before
    have past := agesForward seed (early.trans ok.cap) (ok.clear.earlier early) live before
    omega
  have change : e.j.h (body e.j c k.val) b ≠ e.j.h (body e.j c k.val) v :=
    fun eq => after.ne (age.symm.trans (datedAge.eq eq).symm)
  obtain ⟨w,vw,wb,next⟩ := Thirteen.change_between e.j.ground.regular.right vb change
  obtain ⟨t,tb,steps,q,vq,qt,same,act⟩ := nextCenterRead ok live sw ⟨w,vw,wb,next⟩
  have before := qt.trans tb
  have cur := ok.clear.stay seed ok.cap live vq before
  have ageQ : datedAge e c k q = (phaseTag e c k a).limit := by
    unfold datedAge
    rw [same]
    exact age
  have start := boundary seed (ok.before before) st (av.le.trans vq) cur ageQ
  have opened := beginRise seed (ok.before tb) mid cur start (by rw [same,count]) act steps.2.1 qt
  obtain ⟨n,time⟩ := switches_integer (Nineteen.grid (installed g).qread e.j.w e.j.n) steps.2.1
  refine ⟨n,?_⟩
  rw [←time]
  exact ⟨av.trans steps.1,tb,opened.1,opened.2.trans ageQ⟩

theorem Rise.phase (h : Rise e c i t) :
    phaseTag e c i t = rawStamp (col e.j c i.val t).core.val :=
  ite_eq_right h.room.ne

theorem Rise.atAge (h : Rise e c i t) :
    (phaseTag e c i t).start = datedAge e c i t := by
  rw [h.phase]
  exact congrArg Fin.val h.atStart.symm

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
