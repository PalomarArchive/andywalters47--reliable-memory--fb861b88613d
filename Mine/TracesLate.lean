module

public import Mine.TracesUse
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

/-! Input 1 from local blame in the first 26 slots only. Before v+1,500,000 dwells no mark timer that
started at the strike has run out, so no loss there is a timer loss. If every loss after slot 2 follows
another loss by at most 310 dwells, out of a strictly wider block, then losses stop 6,510 dwells after
slot 2 begins, and slots 3 to 25 are free of losses. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.RecoveryWindow
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {v : Time} {e : j.RecoveryWindow} {r : Rims j.s}

/-- All the slots used here end before the mark timers can. -/
theorem late_slots (j : Stage p d) (v : Time) : slot j v 26 ≤ v+1500000*j.s.high := by
  unfold slot
  rw [show v+45490*j.s.high+((26:ℕ):Time)*(54475*j.s.high) = v+1461840*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- One loss at a time, for losses between slot 2 and slot 26. `G n k w`: pitch k was lost at w out of
a block of n pitches. The earlier loss may lie before slot 2, and nothing is asked of it then. -/
structure LateBlame (e : j.RecoveryWindow) (r : Rims j.s) (v : Time)
    (G : ℕ → ℕ → Time → Prop) : Prop where
  cover : ∀ k, r.L ≤ k → k < r.R → ∀ w ≤ slot j v 26, lossAt j e.y k (slot j v 2) w → ∃ n, G n k w
  size : ∀ n k w, slot j v 2 < w → w ≤ slot j v 26 → G n k w → n ≤ 21
  step : ∀ n k w, slot j v 2 < w → w ≤ slot j v 26 → G n k w → ∃ w' ≤ w, w ≤ w'+310*j.s.high ∧
    (w' ≤ slot j v 2 ∨ ∃ k', ∃ m > n, G m k' w')

theorem LateBlame.ends {G} (b : e.LateBlame r v G) (f : ℕ) :
    ∀ n k w, w ≤ slot j v 26 → 22 ≤ n+f → G n k w → w ≤ slot j v 2+(f:Time)*(310*j.s.high) := by
  induction f with
  | zero =>
    intro n k w top fuel g
    by_contra! late
    have := b.size n k w (le_self_add.trans_lt late) top g
    omega
  | succ f ih =>
    intro n k w top fuel g
    rcases le_or_gt w (slot j v 2) with early|late
    · exact early.trans le_self_add
    obtain ⟨w',le,near₀,out⟩ := b.step n k w late top g
    have back : w' ≤ slot j v 2+(f:Time)*(310*j.s.high) := by
      rcases out with o|⟨k',m,more,o⟩
      · exact o.trans le_self_add
      exact ih m k' w' (le.trans top) (by omega) o
    refine near₀.trans ((add_le_add_left back _).trans (le_of_eq ?_))
    push_cast
    ring

/-- After slot 2 the band loses nothing until slot 26. -/
theorem LateBlame.quiet {G} (b : e.LateBlame r v G) : ∀ i ≤ 22, ¬e.hit r v (3+i) := by
  rintro i hi ⟨k,lk,kr,w,date,sw,gone,c,sc,cw,old⟩
  have start : slot j v 3 ≤ slot j v (3+i) := slot_mono j v (by omega)
  have low : slot j v 2 ≤ slot j v 3 := slot_mono j v (by omega)
  have top : w ≤ slot j v 26 := date.2.trans (slot_mono j v (by omega))
  obtain ⟨n,g⟩ := b.cover k lk kr w top
    ⟨(low.trans start).trans_lt date.1,sw,gone,c,(low.trans start).trans sc,cw,old⟩
  have stop := b.ends 22 n k w top (by omega) g
  refine absurd (start.trans_lt date.1) (not_lt.mpr (stop.trans ?_))
  rw [slot_step j v 2]
  refine add_le_add_right ?_ _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
end Stage.RecoveryWindow

namespace GTargets
open Stage Stage.RecoveryWindow Fifteen

/-- Input 1 as a local fact about the first 26 slots. -/
def LateL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        e.planted r' a (j.warmEnd (slot j v 25) r') ∧ ∃ G, e.LateBlame r' v G

theorem quiet_of_late (h : LateL) : QuietL := by
  intro g j init e req i v a b r rem tip w dark
  obtain ⟨r',shape,l,hr,out,G,blame⟩ := h g j init e req rem tip w dark
  exact ⟨r',shape,l,hr,3,by omega,by omega,out,blame.quiet⟩

theorem actual_of_late (one : LateL) (two : LongClocks) (three : NearTipL) (four : WideStrike) :
    actualOn ‹_› := actual_of_quiet (quiet_of_late one) two three four
end GTargets
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_late
