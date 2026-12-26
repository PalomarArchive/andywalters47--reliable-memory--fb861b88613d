module

public import Gacs.Paper.S17.RidgeClock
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

/-! §17.2. First possible loss inside an exterior row. -/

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
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- No old member away from the facing positions can be
the first to die. The final observation is strictly before
the loss, so simultaneous failures are included. -/
theorem ridge_life (f : funded j.s) (cover : e.contained r)
    (g : flank (j:=j) r k) (fixed : ¬lip (j:=j) r k)
    (bt : b < t) (stop : t ≤ e.v)
    (seen : ∀ n, flank (j:=j) r n → ∀ w ∈ Set.Ico a t, e.durable n w) :
    member j.A (Nineteen.place j.s e.y k) t := by
  let y := Nineteen.place j.s e.y k
  have on := g.1
  have ok := (cover _ g.1 g.2).2.1
  have start := (q.live on ok).live _ ⟨(q.live on ok).first,le_rfl⟩
  by_contra lost
  obtain ⟨w,bw,wt,sw,dead,old⟩ := firstExit (x:=y) (P:=fun z => (j.A.F z).kind = .member)
    j.ground.regular.right j.ground.regular.finite bt.le start lost
  have safe (z : Time) (bz : b ≤ z) (zt : z ≤ t) :=
    q.tested on ok ((q.live on ok).first.trans bz) (zt.trans stop)
  obtain ⟨u,act,mem⟩ := outgoing (x:=y) bw (safe w bw.le wt) sw
    (fun _ h => old _ h.1 h.2)
  have minStart : a+j.s.high ≤ b := by
    have h := q.land.near
    rw [two_mul] at h
    exact (add_le_add_right le_self_add _).trans h.le
  have low : a < u := lt_of_add_lt_add_right ((minStart.trans bw.le).trans_lt act.short)
  have high := act.before.trans_le wt
  have links := q.ridge_ports f cover g fixed ⟨low.le,high.le.trans stop⟩
    (fun n l z d => seen n l z ⟨d.1,d.2.trans_lt high⟩)
  exact dead (j.whole_writeOn (j.physical (atTime j.h u) y _ act.called)
    mem links (seen _ g u ⟨low.le,high⟩).2).1
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
