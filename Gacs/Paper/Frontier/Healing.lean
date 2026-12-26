module

public import Wait.Done
public import Finish.Island
public import Gacs.Paper.Frontier.Header24
public import Gacs.Paper.Frontier.Rim24
public import Sound23.Pin
public import Gacs.Paper.Lift21.ScoreTarget
public import Gacs.Paper.Frontier.BirthLifetime
public import Gacs.Paper.Frontier.HueCarry
public import Gacs.Paper.Frontier.BirthEcho
public import Gacs.Paper.Frontier.TimeRelay

/-! Assemble G and the clock from the remaining concrete cases. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable (g : Goal)
open Fifteen

variable (j : Stage (Assembly.receiver.design g) g.val)

/-- §§16–17 → §19.5. A conflicting earlier stamp is excluded
on the physical timeline. The width and warm-start inputs are
also used by §21.3. No post-Purge trace is supplied here. -/
theorem hand (init : j.startBirth) : handover j.r j.h :=
  j.guarded_handover (Assembly.receiver.room g) init

end
end Gacs.Paper.Frontier

