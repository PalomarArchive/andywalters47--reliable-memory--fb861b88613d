module

public import Gacs.Paper.Frontier.WorkBandDirect
public import Gacs.Paper.Gap15.RimAge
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
public import Finish.Opening

/-! §20.2. Every directly clean task passes a local decision strip on the actual rule, even if the arm tips lie outside the test and no clock bound there is supplied. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending
variable (j : Stage D δ) (e : j.Task)
  (room : Lift21.wideEnough ≤ j.s.plan.R) (init : j.startBirth)
  (clear : e.clearWork)
include room init clear

theorem rimSafe : j.rimClear e.x (seedAt j.s e.u) e.v := by
  let q := Closed.fromPair j e.x e.a e.u e.v e.openAt e.event
  have earlier := seed_date (fundedStart j e room init clear)
  rintro y ⟨k,on,near⟩ t lo hi
  apply Fourteen.cover
  rintro w low high ⟨z,side,bad⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have edge : 25*|y-Nineteen.place j.s e.x k| ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1,Nat.cast_mul]
    have size : (25:ℤ) ≤ j.s.Q := by have := (stages j.s).1;omega
    exact mul_le_mul (by omega) near (abs_nonneg _) (by omega)
  have close : |z-y| ≤ 5*(j.s.B:ℤ) := by
    rw [Ten.in_I] at side
    simp only [ite_true,show j.M.B = j.s.B from rfl] at side
    rw [abs_eq_max_neg]
    omega
  have back := earlier.ge.trans (add_le_add_left (le_self_add.trans lo.le) (2*j.s.high))
  exact clear w ⟨z,test_band on edge close,⟨q.window.early w
    (back.trans_lt ((add_lt_add_left low (2*j.s.high)).trans_eq (by ring))),
    high.trans ((add_le_add_left hi _).trans q.window.stop)⟩,bad⟩

theorem firstHigh :
    let a := seedAt j.s e.u
    ∃ t, Stretch j e.x a t (j.s.Q/2) ∧ e.u ∈ Set.Icc a t ∧
      a+(lead j.s:Time)*j.s.high ≤ t ∧ t ≤ e.v := by
  intro a
  have big := room_of_width _ room
  have open₀ : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  have mark := Twenty.captured_first j.gridline open₀ e.openAt e.event
  have start := seed_date (fundedStart j e room init clear)
  change a+2*j.s.high = e.u at start
  have before : a ≤ e.u := le_self_add.trans start.le
  have one : a+j.s.high ≤ e.u :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans start.le
  have endAt := e.event.2.2.1.1.le
  have young (w : Time) (d : w ∈ Set.Icc a e.u) :=
    mark.2.1 w d.2 (start.ge.trans (add_le_add_left d.1 _))
  have first (w : Time) (d : w ∈ Set.Icc a e.u) : j.openAge e.x (j.s.Q/2) w := by
    have age : 4*(stateRow j.r j.h e.x w (j.s.Q/2)).age.val ≤ 3*j.s.Q :=
      (young _ d).2
    have long : 400000000*j.s.Q ≤ j.s.U := fresh_charge big
    have size := (stages j.s).1
    unfold openAge
    omega
  have width := (stages j.s).1
  have strip (v : Time) (upper : v ≤ e.v)
      (cold : ∀ w ∈ Set.Ico a v, j.belowAtOn e.x (j.s.Q/2) w) :
      j.RimStrip e.x a v (j.s.Q/2) :=
    ⟨Gap15.affordable big,⟨by omega,by omega⟩,
      fun y loc t l h => rimSafe j e room init clear y loc t l (h.trans upper),
      fun i on t pos => directGuard j e room init clear i on t ⟨pos.1,pos.2.trans upper⟩,
      fun t hit early => (young _ ⟨hit.1,early.le.trans start.le⟩).1,cold⟩
  have high : ∃ t ∈ Set.Icc a e.v, ¬j.belowAtOn e.x (j.s.Q/2) t := by
    by_contra! no
    have running := strip e.v le_rfl (fun w d => no w ⟨d.1,d.2.le⟩)
    obtain ⟨w,pos,old⟩ := intermediate j e room init clear
      (running.rows _ ⟨before.trans endAt,le_rfl⟩).cohort
    exact old (no w ⟨before.trans pos.1.le,pos.2.le⟩)
  obtain ⟨t,l,r,old,cold⟩ := j.find_high (first a ⟨le_rfl,before⟩) high
  have date : e.u ≤ t := le_of_not_gt fun h => old (first t ⟨l.le,h.le⟩).early
  have path := strip t r cold
  exact ⟨t,⟨path,big,lowRow.opening (young _ ⟨le_rfl,before⟩).2,one.trans date,old⟩,
    ⟨before,date⟩,path.reached (one.trans date) (first _ ⟨le_self_add,one⟩) old,r⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
