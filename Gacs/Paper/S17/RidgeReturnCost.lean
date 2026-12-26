module

public import Gacs.Paper.S17.RidgeWitness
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

/-! §17.2. A second retreat needs another paid disappearance well before the facing death. -/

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


/-- A genuinely charged lip opposing a clean pitch cannot retreat
without a new grant and a new loss of that pitch. The second loss is
already complete by the funded lead, at least 258 periods. -/
theorem paid_retreat {c₀ : Time} (rate : fundedLip j.s c₀) (f : funded j.s) (cover : e.contained r)
    {dir : Bool} (edge : mouth (j:=j) r k dir)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (g : e.shielded m) (inside : recessed j.s 44 m)
    (side : if dir then m=k+1 else k=m+1)
    (late : e.u+800000000020*j.s.high ≤ v) (bt : b ≤ t)
    (stop : t ≤ e.v) (fin : t ≤ v+60000000*j.s.high)
    (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    (hot : j.flagged (Nineteen.place j.s e.y k) t = true)
    (due : j.dieLeft (Nineteen.place j.s e.y k) t = 1) :
    ∃ u w d z s, v+67*j.s.high < u ∧
      Restored j.A (Nineteen.place j.s e.y m) d u w z ∧
      supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir ∧
      z < s ∧ s+c₀*j.s.high < t ∧ switch j.h (Nineteen.place j.s e.y m) s ∧
      ¬member j.A (Nineteen.place j.s e.y m) s ∧
      ∀ c ∈ Set.Ico w s, member j.A (Nineteen.place j.s e.y m) c := by
  have step : near j.A (Nineteen.place j.s e.y k) dir = Nineteen.place j.s e.y m := by
    cases dir
    · change k=m+1 at side
      subst k
      exact (j.pitch_next _ _).2
    change m=k+1 at side
    subst m
    exact (j.pitch_next _ _).1
  obtain ⟨z,dates,pair,high,h,zh,buffer,open'⟩ :=
    q.timed_source rate f cover edge L R late bt stop short seen hot due
  have bill := loaded_port (j:=j) pair high
  rw [step] at bill
  have later : b < z := by
    by_contra! old
    have low := e.pre_reset q.land q.prefixRow late inside ⟨dates.1,old⟩
    exact bill.ne' low.1
  have kept := q.live g.1 g.2.1
  have ready : j.M.P.upper ≤ b := by
    have d := q.land.near
    rw [two_mul] at d
    exact le_self_add.trans (le_add_self.trans d.le)
  have safe := e.pre_reset q.land q.prefixRow late inside ⟨kept.first,le_rfl⟩
  obtain ⟨u,w,d,start,entry⟩ := loaded_grant (j:=j) f ready
    (kept.live _ ⟨kept.first,le_rfl⟩) safe.1 later.le
    (fun _ l => q.tested g.1 g.2.1 (kept.first.trans l.1)
      (l.2.trans (dates.2.le.trans stop))) bill
  have ht : h ≤ t := le_self_add.trans buffer.le
  have parent := q.standing cover edge.protected.1
    ⟨dates.1.trans zh,ht.trans stop⟩ (fun n g y e => seen _ g y ⟨e.1,e.2.trans ht⟩)
  obtain ⟨s,ls,_,dead⟩ := q.arrival_lost f g side late start entry
    zh (ht.trans fin) parent pair.1 open'
  obtain ⟨l,zl,ls',sw,out,old⟩ := firstExit (x:=Nineteen.place j.s e.y m)
    (P:=fun g => (j.A.F g).kind = .member) j.ground.regular.right
    j.ground.regular.finite ls.1.le (entry.held z ⟨entry.ordered,le_rfl⟩) dead
  refine ⟨u,w,d,z,l,(q.late_receipt f g late start entry).1,entry,pair,zl,
    (add_le_add_left (ls'.trans ls.2) _).trans_lt buffer,sw,out,?_⟩
  intro c date
  rcases le_total c z with before|after
  · exact entry.held _ ⟨date.1,before⟩
  exact old _ after date.2

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
