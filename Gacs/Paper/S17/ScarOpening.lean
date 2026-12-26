module

public import Gacs.Paper.S17.ScarPrice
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

/-! §17.2. No inherited mark can itself retire an old shoulder before 160 upper periods. -/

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

/-- If a member with an unspent timer vanishes, it must be
the doomed final call at age U−1. -/
theorem lost_final {s : Level} {u : Ten.Input (Control.S s)} {w : Control.D s}
    (write : Control.Follows u w) (m : u.center.2.kind = .member) (lost : w.kind ≠ .member)
    (early : 1 < Fourteen.left u.center.2.death) :
    tailRoom u.center.2.core.val = 0 := by
  rcases departure write m lost with ⟨finish,doom⟩|⟨die,one,_⟩
  · change tailRoom (Control.cells u).center = 0
    have last : (Control.cells u).center.age.val = s.U-1 := finish.1
    have size := (stages s).1
    rw [tailRoom,ite_eq_left doom,last]
    omega
  simp [Fourteen.left,die,one] at early

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- During the guard margins enclosing the strike and for a further 120 upper
periods no old protected member is lost. An inherited order to retire near age
zero is harmless: the call that pulls the letter back also clears the order. -/
theorem no_loss (on : k < j.s.Q) (ok : ¬e.scar k)
    (bt : b ≤ t) (time : t ≤ v+140*j.s.high) :
    member j.A (Nineteen.place j.s e.y k) t := by
  by_contra lost
  let y := Nineteen.place j.s e.y k
  have start := (q.live on ok).live _ ⟨(q.live on ok).first,le_rfl⟩
  have stop : t ≤ e.v := time.trans (le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le)
  have bill : t ≤ b+160*j.s.high := by
    have h := time.trans (add_le_add_left q.land.room _)
    rwa [add_assoc,←add_mul,show (20:Time)+140=160 by norm_num] at h
  obtain ⟨w,bw,wt,sw,dead,old⟩ := firstExit (x:=y) (P:=fun z => (j.A.F z).kind = .member)
    j.ground.regular.right j.ground.regular.finite bt start lost
  have safe (z : Time) (bz : b ≤ z) (zt : z ≤ t) :=
    q.tested on ok ((q.live on ok).first.trans bz) (zt.trans stop)
  obtain ⟨u,act,mem⟩ := outgoing (x:=y) bw (safe w bw.le wt) sw
    (fun _ h => old _ h.1 h.2)
  have last := max_lt bw act.before
  have run : MemberRun j.A y b (max b u) :=
    ⟨j.ground,le_max_left _ _,fun _ h => old _ h.1 (h.2.trans_lt last),
      fun _ h => safe _ h.1 (h.2.trans (last.le.trans wt))⟩
  obtain ⟨cost,price⟩ := opening_budget run (last.le.trans (wt.trans bill))
  have hold := act.held _ (le_max_right _ _) last
  unfold dieLeft at cost
  change tailRoom (j.A.F (j.A.h y b)).toCell ≤ tailRoom (j.A.F (j.A.h y (max b u))).toCell + 242 at price
  rw [hold] at cost price
  have enough : 1 < Fourteen.left (j.readControl y u).center.2.death := by
    have ready : Fourteen.left (j.cell (j.A.h y b)).2.death = 264 := q.timer on ok
    change 1 < Fourteen.left (j.cell (j.A.h y u)).2.death
    omega
  have z := lost_final (j.physical (atTime j.h u) y _ act.called) mem dead enough
  change tailRoom (j.A.F (j.A.h y u)).toCell = 0 at z
  rw [z] at price
  have age := q.initial_age ⟨le_self_add.trans q.land.near.le,le_rfl⟩ on
  have size := q.core.size
  have soft : serene (stateRow j.r j.h e.y b k) :=
    ((q.land.base b ⟨le_self_add.trans q.land.near.le,le_rfl⟩).1.2.2 k on).1.2
  let w := stateRow j.r j.h e.y b k
  change (if w.doomed then min j.s.Q (j.s.U-2*j.s.Q-w.age.val) else j.s.Q) ≤ 0+242 at price
  change w.age.on + 5*j.s.Q < j.s.U at age
  rcases soft with still|⟨_,off⟩
  · have same : w.age.on = w.age.val := on_still still _
    split_ifs at price <;> omega
  rw [ite_eq_right (show ¬w.doomed = true from fun h => Bool.false_ne_true (off.symm.trans h))] at price
  omega
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
