module

public import Gacs.Paper.S17.RidgeChildLife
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

/-! §17.2. A genuine double retreat costs both measured physical delays. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

/-- An earlier, genuine charged death in a freshly repaired neighbor.
It was still a member from its actual grant to the final charged read. -/
structure FailedGrant (j : Stage p d) (x : ℤ) (v t : Time) (side : Bool)
    (u w z y s : Time) : Prop where
  paid : v+67*j.s.high < u
  birth : Restored j.A x side u w z
  first : w+260*j.s.high < y
  priced : j.dieLeft x y = 1
  endRead : PhysicalRead j.A x y s
  meet : z < s
  before : s+258*j.s.high < t
  retained : MemberRun j.A x w y
  lost : ¬member j.A x s
  stayed : ∀ h ∈ Set.Ico w s, member j.A x h

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A terminal failure on a rising exterior facing an undamaged
pitch pays two consecutive two-part Die services, at a genuine
grant and on the lip. The 258 price permits both clipped dwells. -/
theorem double_loss {c₀ : Time} (rate : fundedLip j.s c₀) (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (g : e.shielded m) (inside : recessed j.s 44 m)
    (side : if dir then m=k+1 else k=m+1)
    (_rise : 150003 ≤ (stateRow j.r j.h e.y b k).age.on)
    (late : e.u+800000000020*j.s.high ≤ v) (bt : b ≤ t)
    (stop : t ≤ e.v) (fin : t ≤ v+60000000*j.s.high)
    (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    (hot : j.flagged (Nineteen.place j.s e.y k) t = true)
    (due : j.dieLeft (Nineteen.place j.s e.y k) t = 1) :
    ∃ u w d z y s, FailedGrant j (Nineteen.place j.s e.y m) v t d u w z y s ∧ s+c₀*j.s.high < t ∧
      supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir := by
  obtain ⟨u,w,d,z,s,paid,entry,pair,zs,buffer,sw,gone,live⟩ :=
    q.paid_retreat rate f cover edge L R g inside side late bt stop fin short seen hot due
  have st : s ≤ t := le_self_add.trans buffer.le
  have end' := st.trans stop
  have aw : a ≤ w := (q.live g.1 g.2.1).first.trans (q.land.drySide.le.trans
    (le_self_add.trans (paid.le.trans entry.before.le)))
  obtain ⟨y,first,_,read,price,keep⟩ := grant_duration f q.core.size entry.born entry.started
    (entry.ordered.trans_lt zs) sw gone (fun _ l => q.tested g.1 g.2.1 (aw.trans l.1)
      (l.2.trans end')) live
      (st.trans (short.trans (add_le_add_left (q.land.drySide.le.trans
        (le_self_add.trans (paid.le.trans entry.before.le))) _)))
  have little : s+258*j.s.high < t := lt_of_le_of_lt
    (add_le_add_right (mul_le_mul_of_nonneg_right rate.fast zero_le) _) buffer
  exact ⟨u,w,d,z,y,s,⟨paid,entry,first,price,read,zs,little,keep,gone,live⟩,buffer,pair⟩

end Urgent

/-- The four paid portions yield a single lower bound
on the physical time elapsed before an exterior loss. -/
theorem FailedGrant.limit {u w z y s : Time} (g : FailedGrant j x v t dir u w z y s) :
    v+585*j.s.high < t := by
  rw [show (585:Time)=67+260+258 by norm_num,add_mul,add_mul,←add_assoc,←add_assoc]
  exact (add_lt_add_left ((add_lt_add_left (g.paid.trans g.birth.before) _).trans
    (g.first.trans g.endRead.before)) _).trans g.before

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
