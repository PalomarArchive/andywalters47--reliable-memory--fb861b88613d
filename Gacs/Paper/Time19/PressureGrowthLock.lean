module

public import Gacs.Paper.Time19.PressureFinalStage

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
variable {j : Address e.j.s}

theorem followsCount.growthLock (d : followsCount e c k u i b) (seed : Seeded)
    (ok : Ordered e c b) (st : stands e c j u) (uq : u ≤ q) (qt : q ≤ t) (dt : t ≤ b)
    (grow : gGrowing (col e.j c j.val q).core.val) :
    gGrowing (col e.j c j.val t).core.val := by
  obtain ⟨f,book⟩ := ok.rules
  have qb := qt.trans dt
  have prior := ok.clear.stay seed ok.cap st uq qb
  have later := ok.clear.stay seed ok.cap prior qt dt
  have after : datedAge e c k u < datedAge e c j q := by
    by_contra! small
    have before := d.1.sameGate seed (ok.before qb) uq st small
    exact before.2.not_ge ((prior.ready seed ok.clear ok.cap qb).beyond grow)
  have ages := agesForward seed (dt.trans ok.cap) (ok.clear.earlier dt) prior qt
  have constant := (d.written seed ok book later dt (after.trans_le ages)).trans
    (d.written seed ok book prior qb after).symm
  have lo : (col e.j c j.val t).core.val.stageStart.val = (col e.j c j.val q).core.val.stageStart.val :=
    congrArg Stamp.start constant
  have width : (col e.j c j.val t).core.val.size.val = (col e.j c j.val q).core.val.size.val :=
    congrArg Stamp.width constant
  have endAt : datedAge e c j t < (col e.j c j.val t).core.val.stageEnd.val := by
    have now := d.written seed ok book later dt (after.trans_le ages)
    have known := d.1.read.raw seed (ok.before d.2.1)
    have finish := d.endAge seed ok later dt
    change datedAge e c j t < (rawStamp (col e.j c j.val t).core.val).limit
    rw [now]
    have room : datedAge e c k u + 1 < (Stamp.series e.j.s.plan.R f (datedAge e c k u)).limit := by
      rw [←book _ d.2.1 _ d.1.read.1,known]
      exact lt_of_le_of_lt (after.trans_le ages) finish
    rw [(Stamp.forward (Nat.le_succ _) room).2,←book _ d.2.1 _ d.1.read.1,known]
    exact finish
  exact ⟨by rw [lo,width];exact grow.1.trans ages,endAt⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
