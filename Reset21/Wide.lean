module

public import Reset21.Long
public import Barrier21.Watch

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reset
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage Barrier
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

def longEnd (s : Level) (b : Time) := b+8000000*halfRead s

structure LongCollapse (j : MachineStage g) (o : ℤ) (c r v l b : Time) : Prop
    extends Collapse j o c r v l b where
  wide : j.clearBand o l (longEnd j.s b)
  toV : longEnd j.s b ≤ v

theorem wide (init : j.startBirth) (last : LastStamp j e.x c e.v)
    (gap : FirstGap j e.x c r e.v) (none : ¬ EarlyStrike j e.x c r)
    (far : DistantStrike j e.x r e.v) :
    ∃ l b, LongCollapse j e.x c r e.v l b := by
  obtain ⟨X,q,on,late,upper,bad,_⟩ := far
  have early : c < q+8*j.s.high := ((gap.after.trans le_self_add).trans_lt late).trans_le le_self_add
  have cluster := cluster_of last (X:=X) (h:=q) ⟨on,early,upper,bad⟩
  obtain ⟨l,b,down⟩ := collapse last gap (cluster.old_enough init last) none
  have date := down.date
  have pos := positive j.s
  have scale := huge j
  have fee : longEnd j.s b+20*j.s.high ≤ q := by
    unfold longEnd
    rify at date pos scale late ⊢;linarith only [date,pos,scale,late]
  have stop : longEnd j.s b ≤ e.v := by
    rify at pos fee upper ⊢;linarith only [pos,fee,upper]
  exact ⟨l,b,down,(cluster.pre stop fee).dry down.start le_rfl,stop⟩

namespace LongCollapse
variable (h₀ : LongCollapse j o c r v l b)
include h₀

theorem paid : Doom.LongSpan j o b (longEnd j.s b) ∧ j.pitchGuard o b (longEnd j.s b) := by
  have span : attribSpan j.s = 846302829*halfRead j.s := by
    have eq : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
      unfold attribSpan destruction tau attribUnits
      push_cast
      ring
    rw [eq,show attribUnits=846302829 by decide]
    unfold halfRead
    push_cast
    ring
  have limit : longEnd j.s b ≤ b+attribSpan j.s := by
    rw [span]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact Doom.longWatch (funds j) (j.outer_rim h₀.wide) (h₀.start.le.trans_lt h₀.toCollapse.before)
    le_rfl limit h₀.closed.row.1 h₀.closed.closed h₀.closed.cold

theorem young (site : i < j.s.Q) :
    Seventeen.young j.A (Seventeen.baseAt j.A o i) b (longEnd j.s b) := by
  obtain ⟨a,eq⟩ := exists_add_of_le (le_add_self.trans h₀.toCollapse.warmup)
  rw [add_comm] at eq
  have al := le_of_add_le_add_right (h₀.toCollapse.warmup.trans eq.le)
  have ready : 2*j.s.high ≤ a := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 10) zero_le).trans (le_add_self.trans al)
  have past : a+j.s.high < b := by
    rw [eq,two_mul]
    exact add_lt_add_right (lt_add_of_pos_right _ (positive j.s)) _
  have size : longEnd j.s b ≤ a+reachSpan j.s := by
    have scale := huge j
    have pos := positive j.s
    unfold longEnd
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at scale pos eq ⊢;linarith only [scale,pos,eq]
  have bank := (checked_from h₀.wide).paid al le_rfl ready size
  let x := Splice.pitch j o i
  obtain ⟨col,see⟩ := bank.check i site x (by simp [x])
  intro t start stop absent live
  by_contra! age
  have old : Mature (atCell j.A ⟨x,t⟩) 0 := ⟨live,absent,age.trans (Nat.le_refl _)⟩
  have prior := (col.short stop).old_role (j.table (funds j)) j.orders
    (stop.trans size) old (Nat.zero_le _) past start (see b ⟨le_self_add.trans past.le,start.trans stop⟩)
  exact prior.2 (h₀.closed.row.1.2.2 i site).2

end LongCollapse

end
end Gacs.Paper.Frontier.Cradle.Glass.Reset
