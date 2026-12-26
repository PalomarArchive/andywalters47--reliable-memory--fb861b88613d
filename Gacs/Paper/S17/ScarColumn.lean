module

public import Finish.Tail
public import Gacs.Paper.S17.ScarRead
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

/-! §17.2. Retain an outer member at the first disputed date, including pending physical calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

theorem survived (on : k < j.s.Q) (ok : ¬e.scar k)
    (bt : b < t) (time : t ≤ v+140*j.s.high)
    (_prior : ∀ u ∈ Set.Ico a t, e.durable k u) :
    member j.A (Nineteen.place j.s e.y k) t := by
  let y := Nineteen.place j.s e.y k
  have start := (q.live on ok).live _ ⟨(q.live on ok).first,le_rfl⟩
  have stop : t ≤ e.v := time.trans (le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le)
  have limit : t ≤ b+160*j.s.high := by
    have h := time.trans (add_le_add_left q.land.room _)
    rwa [add_assoc,←add_mul,show (20:Time)+140=160 by norm_num] at h
  by_contra lost
  obtain ⟨w,bw,wt,sw,dead,old⟩ := firstExit (x:=y) (P:=fun z => (j.A.F z).kind = .member)
    j.ground.regular.right j.ground.regular.finite bt.le start lost
  have safe (z : Time) (bz : b ≤ z) (zt : z ≤ t) :=
    q.tested on ok ((q.live on ok).first.trans bz) (zt.trans stop)
  obtain ⟨u,act,mem⟩ := outgoing (x:=y) bw (safe w bw.le wt) sw
    (fun _ h => old _ h.1 h.2)
  have last := max_lt bw act.before
  have run : MemberRun j.A y b (max b u) :=
    ⟨j.ground,le_max_left _ _,fun _ h => old _ h.1 (h.2.trans_lt last),
      fun _ h => safe _ h.1 (h.2.trans (last.le.trans wt))⟩
  have hold := act.held _ (le_max_right _ _) last
  rcases departure (j.physical (atTime j.h u) y _ act.called) mem dead with
    ⟨done,mark⟩|⟨die,one,_⟩
  · have here : b ∈ Set.Icc a b := ⟨(q.live on ok).first,le_rfl⟩
    have full := serene.tail ((q.land.base b here).1.2.2 k on).1.2 (q.initial_age here on)
    have go := tail_run (n:=0) run ((last.le.trans (wt.trans limit)).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) full
    have size := q.core.size
    have marked : (j.A.F (j.A.h y (max b u))).doomed = true := by rw [hold]; exact mark
    have dry := tail_dry (x:=atCell j.A ⟨y,max b u⟩) go (show 0+150002 < j.s.Q by omega) marked
    change (j.A.F (j.A.h y (max b u))).age.val+2*j.s.Q < j.s.U at dry
    rw [hold] at dry
    have cut : (j.A.F (j.A.h y u)).age.val = j.s.U-1 := done.1
    omega
  have cost := (opening_budget run (last.le.trans (wt.trans limit))).1
  unfold dieLeft at cost
  rw [hold] at cost
  have eq : Fourteen.left (j.cell (j.A.h y u)).2.death = 1 := by
    change (j.cell (j.A.h y u)).2.death.dying = true at die
    change (j.cell (j.A.h y u)).2.death.wait.val = 1 at one
    simp [Fourteen.left,die,one]
  have ready : Fourteen.left (j.cell (j.A.h y b)).2.death = 264 := q.timer on ok
  omega

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
