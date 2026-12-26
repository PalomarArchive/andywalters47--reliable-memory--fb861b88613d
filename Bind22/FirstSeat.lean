module

public import Bind22.EarlyBid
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x y z O : ℤ}
  {r : Rims j.s}
namespace Urgent
variable (q : e.Urgent i v a b)
include q



theorem first_seat (f : funded j.s) {dir : Bool} (on : k < j.s.Q)
    (free : ¬e.scar k) (way : if dir then (k:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (k:ℤ))
    (last : T ≤ v+60000000*j.s.high) (mem : belonging j.A e.y (Nineteen.place j.s e.y k) T) :
    let y := Nineteen.place j.s e.y k
    (∀ t ∈ Set.Icc a T, member j.A y t) ∨
    ∃ u v' s, Locus.Taken j.A y (v+180*j.s.high) T e.y u v' dir ∧
      belonging j.A e.y (Gap15.near j.A y dir) u ∧
      v+178*j.s.high ≤ s ∧ s < u ∧ u < s+2*j.s.high ∧
      member j.A (Gap15.near j.A y dir) s ∧ 21 < depthAt j.A (Gap15.near j.A y dir) s dir := by
  let y := Nineteen.place j.s e.y k
  let B := v+109*j.s.high
  have start := q.holdsOutside on free
  by_cases held : ∀ t ∈ Set.Icc a T, member j.A y t
  · exact .inl held
  push Not at held
  obtain ⟨t,ht,missing⟩ := held
  have cut : B < t := lt_of_not_ge (fun e => missing (start.live _ ⟨ht.1,e⟩))
  obtain ⟨w,late,wt,sw,bad,alive⟩ := firstExit (x:=y)
    (P:=fun row => (j.A.F row).kind = .member)
    j.ground.regular.right j.ground.regular.finite cut.le
    (start.live _ ⟨start.first,le_rfl⟩) missing
  have top := wt.trans (ht.2.trans last)
  have safe := q.tested on free (start.first.trans late.le) (top.trans q.room.le)
  obtain ⟨u,read,live⟩ := outgoing (x:=y) late safe sw (fun _ h => alive _ h.1 h.2)
  have bu : b ≤ u := by
    apply le_of_add_le_add_right (a:=j.s.high)
    have m : b+j.s.high ≤ v+109*j.s.high :=
      add_le_add q.land.drySide.le (le_mul_of_one_le_left zero_le (by norm_num))
    exact m.trans (late.le.trans read.short.le)
  have ab := le_self_add.trans q.land.near.le
  have run : MemberRun j.A y a u := by
    refine ⟨j.ground,ab.trans bu,?_,fun o h =>
      q.tested on free h.1 (h.2.trans (read.before.le.trans (top.trans q.room.le)))⟩
    intro o ho
    rcases le_total o B with early|old
    · exact start.live _ ⟨ho.1,early⟩
    exact alive o old (ho.2.trans_lt read.before)
  have out := j.physical (atTime j.h u) y _ read.called
  have when₀ : v+180*j.s.high < w := by
    rcases departure out live bad with ⟨done,marked⟩|⟨die,wait,_⟩
    · exfalso
      apply q.cold_rim on run (read.before.le.trans top)
      refine ⟨marked,?_⟩
      have fin : (stateRow j.r j.h e.y u k).age.val = j.s.U-1 := done.1
      rw [fin]
      unfold Level.U Level.stop
      omega
    have long := last_margin (run.during ab bu le_rfl) (q.timer on free).ge (final_bill die wait)
    refine lt_of_le_of_lt ?_ (long.trans read.before)
    refine le_trans (add_le_add_left q.land.room _) ?_
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine .inr (q.early_bid (g:=k) f rfl ⟨by omega,by omega⟩ way last mem ?_)
  intro whole
  have alive' := whole w ⟨when₀,wt.trans ht.2⟩ sw
  have act : (atCell j.A ⟨y,u⟩).kind.live := by
    change (j.A.F (j.A.h y u)).kind.live
    rw [show (j.A.F (j.A.h y u)).kind = .member from live]
    trivial
  rcases (j.protocol f).table.switch _ _ (Gap15.Table.vertical read.called act alive') with same|finish
  · exact bad (same.1.symm.trans live)
  exact bad (((Fifteen.finish_survives finish alive').2.2.2.2).elim id (fun h => h.symm.trans live))

end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
