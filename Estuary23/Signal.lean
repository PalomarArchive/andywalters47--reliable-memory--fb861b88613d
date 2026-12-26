module

public import Estuary23.Authorize
public import Estuary23.OneGap23

/-! Use the actual signal on the indicated side and the actual physical strip.
The budget needed to retain both readings is the same on either branch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle
open WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}

theorem actual_reach (init : j.startBirth) (d : Bool) (T : Time) (q : ℤ) (c : Time)
    (signal : armSignal j e d T q)
    (cap : captures j.r j.h (Ten.shift e.x (!d) j.s.next.B) c)
    (fee : 3*j.s.high ≤ c)
    (clear : j.clearBand (Ten.shift e.x (!d) j.s.next.B) (leadIn j.s c)
      (max (c+j.s.next.high) e.v))
    (past : c ≤ T) (soon : T ≤ c+j.s.next.high) : settled j e d := by
  obtain ⟨before,bound,mem,late,grows,hue⟩ := signal
  exact Wings.reachBirth (g:=g) (j:=j) init e (!d) rfl cap fee clear T past soon mem
    (lt_of_le_of_lt le_self_add late) (by simpa only [Bool.not_not] using grows)
    (bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
    before hue

theorem actual_window (init : j.startBirth) (clock : Twenty.Clock j.r j.h j.c j.M)
    (installed : Harbor.installed j init) (survey : Survey j e)
    (d : Bool) (T : Time) (q : ℤ) (S : Time) (signal : armSignal j e d T q)
    (begins : e.a ≤ S) (dry : j.clearBand (Ten.shift e.x (!d) j.s.next.B) S T)
    (lead : S+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s) : settled j e d := by
  have reach := fun c => actual_reach (g:=g) (j:=j) init d T q c signal
  obtain ⟨before,bound,mem,late,grows,hue⟩ := signal
  exact Harbor.payWindow (g:=g) (j:=j) (d:=d) init clock installed survey rfl before
    (bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
    mem late grows hue begins dry lead (Harbor.authorize e) reach

theorem resolve_gap (init : j.startBirth) (clock : Twenty.Clock j.r j.h j.c j.M)
    (installed : Harbor.installed j init) (other : ¬ RecentGerm j e)
    (short : ShortOwner j e) (survey : Survey j e) (print : sealedRead (g:=g) j e) :
    Newborn.originAt j e ∨ OldStrike j e := by
  obtain ⟨x,b,owner,bound⟩ := short
  rcases oneGap (g:=g) (j:=j) (WingLine.tied j) init print.there other owner bound
      survey (actual_window init clock installed survey)
      (actual_reach init) with ⟨d,⟨z,bid⟩,here⟩|old
  · exact .inl (.inl ⟨(!d,z),bid,here⟩)
  exact .inr ⟨x,b,owner,bound,old⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
