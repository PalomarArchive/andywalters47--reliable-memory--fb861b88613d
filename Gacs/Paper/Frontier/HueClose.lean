module

public import Gacs.Paper.Frontier.Rim24
public import Gacs.Paper.Frontier.HueFirst
public import Gacs.Paper.Frontier.Header24
public import Gacs.Paper.Frontier.HueCreep
public import Gacs.Paper.Frontier.HueSweep
public import Gacs.Paper.Frontier.HuePair
public import RingTarget
public import Gacs.Paper.Frontier.HueRoot
public import Gacs.Paper.Frontier.IgnitionUse
public import Gacs.Paper.Frontier.Deployed

/-! §21.12. The color field for every level of the installed machine. The two-input caller is in Target. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open SelfOrg

theorem sweepProved (g : Goal) (r : Rise (Assembly.receiver.design g) g.val) (init : (Cradle.Splice.lower r).startBirth) :
    WorkBand.Cycle.Shelter.Duet.FirstInk.SweepAt r (2^300) := HueFilm.sweep_at (Assembly.receiver.large g) init

/-- The field `originTrace` of the frontier. -/
theorem originTraceProved (g : Goal) (r : Rise (Assembly.receiver.design g) g.val) (init : (Cradle.Splice.lower r).startBirth) :
    Cradle.Splice.RimOnly r :=
  (Cradle.Splice.rim_iff_noFirst r init (Assembly.receiver.large g)).mpr
    (WorkBand.Cycle.Shelter.Duet.FirstInk.noFirst_of_border (R:=r) (Assembly.receiver.large g) init
      (WorkBand.Cycle.Shelter.Duet.FirstInk.border_of_sweep (R:=r) (Assembly.receiver.large g) init (sweepProved g r init)))

/-- The same field in its first wording. -/
theorem localInkProved (g : Goal) (r : Rise (Assembly.receiver.design g) g.val) (init : (Cradle.Splice.lower r).startBirth)
    (run : Stage.evaluated Assembly.receiver g (Cradle.Splice.lower r)) : FirstHue.LocalInk r :=
  Cradle.Splice.local_ink_of_noFirst g r init run
    ((Cradle.Splice.rim_iff_noFirst r init (Assembly.receiver.large g)).mp (originTraceProved g r init))
    (Cradle.Splice.header_of_capture g r run)

#print axioms sweepProved
#print axioms originTraceProved
#print axioms localInkProved
end Gacs.Paper.Frontier
