module

public import Gacs.Paper.S17.RidgeDouble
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

/-! §17.2. The first planted-row exception must come with two actual charged deaths. -/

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

/-- In recovering the exterior, it suffices to exclude an actual payment
on a newly installed neighbor. All of its guards, its two simultaneous
clock tests and the intervening exposure prices come with the payment. -/
theorem against_departure {c₀ : Time} (rate : fundedLip j.s c₀) (f : funded j.s) (cover : e.contained r)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (late : e.u+800000000020*j.s.high ≤ v) (stop : t ≤ e.v)
    (time : t ≤ b+100000*j.s.high)
    (fin : t ≤ v+60000000*j.s.high)
    (rise : ∀ k, lip (j:=j) r k → 150003 ≤ (stateRow j.r j.h e.y b k).age.on)
    (outer : ∀ k dir, mouth (j:=j) r k dir →
      ∃ m, e.shielded m ∧ recessed j.s 44 m ∧ (if dir then m=k+1 else k=m+1))
    (clear : ∀ k dir m (u w z y s h : Time) d, mouth (j:=j) r k dir →
       e.shielded m → recessed j.s 44 m → (if dir then m=k+1 else k=m+1) → h < t → e.planted r a h →
       (∃ z ∈ Set.Ioc h t, PhysicalRead j.A (Nineteen.place j.s e.y k) h z ∧
         ¬member j.A (Nineteen.place j.s e.y k) z) →
       FailedGrant j (Nineteen.place j.s e.y m) v h d u w z y s →
       s+c₀*j.s.high < h → supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir → False) :
    e.planted r a t := by
  intro k side c date
  let P := fun c : Config ℤ j.L.S => ∀ l, flank (j:=j) r l →
    let z := j.A.F (c (Nineteen.place j.s e.y l))
    z.kind = .member ∧ z.age.on < j.s.U-1
  suffices h : P (atTime j.h c) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=c) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro w h old l pos
  rcases le_or_gt w b with early|later
  · exact q.start_row pos.1 ⟨h.1,early⟩
  have present := h.2.trans date.2
  have last := present.trans stop
  have short := present.trans time
  have seen (n : ℕ) (z : flank (j:=j) r n) (u : Time) (p : u ∈ Set.Ico a w) :
      e.durable n u := old u p n z
  have live : member j.A (Nineteen.place j.s e.y l) w := by
    by_cases tip : lip (j:=j) r l
    · by_contra lost
      obtain ⟨dir,edge⟩ : ∃ dir, mouth (j:=j) r l dir := by
        rcases tip.2 with yes|no
        · exact ⟨true,by omega,by omega,yes⟩
        exact ⟨false,by omega,by omega,no⟩
      obtain ⟨z,range,gone⟩ := q.ridge_breach f cover edge L R late later.le last short seen lost
      obtain ⟨h,period,act,lost₀,_,dying,ready,flag,_⟩ := gone
      have hw := act.before.trans_le range.2
      have ht := hw.trans_le present
      have paid := final_bill (j:=j) (x:=Nineteen.place j.s e.y l) (u:=h) dying ready
      have past : e.planted r a h := fun n g z d => seen n g z ⟨d.1,d.2.trans_lt hw⟩
      obtain ⟨m,g,room,step⟩ := outer l dir edge
      obtain ⟨u,p,d,v',y,s,bill,buffer,paired⟩ := q.double_loss rate f cover edge L R g room step
        (rise l tip) late period.1.le (ht.le.trans stop) (ht.le.trans fin)
        (ht.le.trans time) past flag paid
      exact clear l dir m u p v' y s h d edge g room step ht past
        ⟨z,⟨act.before,range.2.trans present⟩,act,lost₀⟩ bill buffer paired
    exact q.ridge_life f cover pos tip later last seen
  have ab := (q.live pos.1 (cover _ pos.1 pos.2).2.1).first
  have run : MemberRun j.A (Nineteen.place j.s e.y l) b w := by
    refine ⟨j.ground,later.le,?_,fun _ ls =>
      q.tested pos.1 (cover _ pos.1 pos.2).2.1 (ab.trans ls.1) (ls.2.trans last)⟩
    intro u range
    rcases range.2.eq_or_lt with eq|lt
    · exact eq.symm ▸ live
    exact (seen l pos _ ⟨ab.trans range.1,lt⟩).1
  by_cases tip : lip (j:=j) r l
  · exact ⟨live,q.ridge_age pos.1 (cover _ pos.1 pos.2).2.1 run short ((by decide : 150002 ≤ 150003).trans (rise l tip))⟩
  have span : w ≤ b+200000*j.s.high :=
    short.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have spend := q.ridge_sum f cover pos tip run last span seen
  have start := q.initial_age ⟨ab,le_rfl⟩ pos.1
  have := q.core.size
  exact ⟨live,show (stateRow j.r j.h e.y w l).age.on < j.s.U-1 by omega⟩



/-- Forget the specific departure if the charged observations
alone already suffice to exclude a breach. -/
theorem against_meter {c₀ : Time} (rate : fundedLip j.s c₀) (f : funded j.s) (cover : e.contained r)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (late : e.u+800000000020*j.s.high ≤ v) (stop : t ≤ e.v)
    (time : t ≤ b+100000*j.s.high)
    (fin : t ≤ v+60000000*j.s.high)
    (rise : ∀ k, lip (j:=j) r k → 150003 ≤ (stateRow j.r j.h e.y b k).age.on)
    (outer : ∀ k dir, mouth (j:=j) r k dir →
      ∃ m, e.shielded m ∧ recessed j.s 44 m ∧ (if dir then m=k+1 else k=m+1))
    (clear : ∀ k dir m (u w z y s h : Time) d, mouth (j:=j) r k dir →
       e.shielded m → recessed j.s 44 m → (if dir then m=k+1 else k=m+1) → h < t → e.planted r a h →
       FailedGrant j (Nineteen.place j.s e.y m) v h d u w z y s →
       s+c₀*j.s.high < h → supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir → False) :
    e.planted r a t := by
  refine q.against_departure rate f cover L R late stop time fin rise outer ?_
  intro k dir m u w z y s h d edge g r side ht past _ bill buffer pair
  exact clear k dir m u w z y s h d edge g r side ht past bill buffer pair

/-- The minimum service price gives an unconditional alternative
valid for the current control rule. -/
theorem against_payments (f : funded j.s) (cover : e.contained r)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (late : e.u+800000000020*j.s.high ≤ v) (stop : t ≤ e.v)
    (time : t ≤ b+100000*j.s.high)
    (fin : t ≤ v+60000000*j.s.high)
    (rise : ∀ k, lip (j:=j) r k → 150003 ≤ (stateRow j.r j.h e.y b k).age.on)
    (outer : ∀ k dir, mouth (j:=j) r k dir →
      ∃ m, e.shielded m ∧ recessed j.s 44 m ∧ (if dir then m=k+1 else k=m+1))
    (clear : ∀ k dir m (u w z y s h : Time) d, mouth (j:=j) r k dir →
       (if dir then m=k+1 else k=m+1) → h < t → e.planted r a h →
       FailedGrant j (Nineteen.place j.s e.y m) v h d u w z y s →
       supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir → False) :
    e.planted r a t := by
  refine q.against_meter (c₀:=258) (.inl rfl) f cover L R late stop time fin rise outer ?_
  intro k dir m u w z y s h d edge _ _ side ht past bill _ pair
  exact clear k dir m u w z y s h d edge side ht past bill pair

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
