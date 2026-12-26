module

public import Estuary23.PayGuard

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 1650000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x : ℤ}
  {s t u v a b z T : Time}

structure Charge (j : MachineStage g) (e : j.New) (o : ℤ) (T : Time) (x : ℤ) (z : Time) : Prop where
  act : Ten.active j.s.next.high e.a z
  site : 10*e.x-21*(j.s.next.B:ℤ) ≤ 10*x ∧ 10*x < 10*e.x+31*(j.s.next.B:ℤ)
  near : j.reach o x
  hit : j.h x z ∈ j.L.L.bad
  actual : j.startBirth
  paid : Twenty.Clock j.r j.h j.c j.M
  recent : T < e.v
  budget : e.v ≤ T+j.s.next.high/4
  after₀ : T ≤ z ∨ e.v ≤ z+j.s.next.high
  before : z ≤ e.v+j.s.next.high

variable (p : Charge j e o T x z)
include p

theorem Charge.timely (live : j.U.L.present (decoded j.r j.h o T))
    (_prior : u ≤ T)
    (still : ∀ t, u ≤ t → t ≤ T → decoded j.r j.h o t = decoded j.r j.h o T) :
    T ≤ u+j.s.next.high := by
  let H := j.s.next.high
  let a := T-H
  by_contra! overdue
  have large : H ≤ T := le_add_self.trans overdue.le
  have eq : a+j.s.next.high=T := tsub_add_cancel_of_le large
  have budget := p.budget
  have pos := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  have high := p.before.trans (add_le_add_left budget _)
  have lo : T ≤ z+j.s.next.high :=
    p.after₀.elim (fun t => t.trans le_self_add) (fun h => p.recent.le.trans h)
  have ac : Ten.active j.s.next.high a z := by
    constructor
    · rify at eq lo pos ⊢;linarith only [eq,lo,pos]
    rify at eq high pos ⊢;linarith only [eq,high,pos]
  have big : 3*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans
      (show 4*j.s.high ≤ j.s.next.high by
        have b := look_fits j.s
        have h := (stages j.s).1
        unfold Nineteen.lookback at b
        unfold Level.high at *
        have paid := Nat.mul_le_mul_right (upper j.s.plan.R j.s.n) (show 4 ≤ 2*j.s.Q by omega)
        have fee := (Nat.cast_le (α:=Time)).mpr paid
        have done := le_trans fee b
        push_cast at done
        exact done)
  let m := a+3*j.s.high
  have order : m ≤ T := (add_le_add_right big a).trans eq.le
  have start : u ≤ m := (le_of_add_le_add_right (overdue.le.trans eq.ge)).trans le_self_add
  obtain ⟨c,co,whole⟩ := guard p.act p.site p.near p.hit ac
  have held : Twenty.wideWatch j.r j.h c o a m T :=
    ⟨whole,co,le_rfl,by
      rify at eq big pos ⊢;linarith only [eq,big,pos],
      by rw [still m start order]; exact live⟩
  have endAt := p.paid.ongoing _ _ _ _ _ held order (fun t left right =>
    (still t (start.trans left) right).trans (still m start order).symm)
  unfold m at endAt
  have h := Damage.positive j.s
  rify at eq h endAt;linarith only [eq,h,endAt]

theorem Charge.task
    (hu : switch (decoded j.r j.h) o u)
    (live : j.U.L.present (decoded j.r j.h o u))
    (left : u ≤ e.v) (price : T ≤ u+j.s.next.high)
    (next : Seven.nextSwitch (decoded j.r j.h) o u t) (stop : t ≤ e.v) :
    ∃ k : j.Task, k.x=o ∧ k.u=u ∧ k.v=t ∧ nearGuard j o k.a := by
  have pos := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  obtain ⟨a,au,cost,first⟩ := anchor hu (div_pos pos (by norm_num : (0:Time)<4))
  have head : Ten.active j.s.next.high a z := by
    have slots := p.budget
    have lo : e.v ≤ z+j.s.next.high :=
      p.after₀.elim (fun t => slots.trans (add_le_add t (by rify at pos ⊢;linarith))) id
    have top := p.before
    constructor
    · rify at left au slots lo pos ⊢;linarith only [left,au,slots,lo,pos]
    rify at price cost slots top pos ⊢;linarith only [price,cost,slots,top,pos]
  have whole := guard p.act p.site p.near p.hit head
  have clear : guarded j.r j.h o a false := by
    rintro k hr ⟨y,h,d⟩
    obtain ⟨c,co,held⟩ := whole
    refine held _ hr ⟨y,?_,d⟩
    change y ∈ Ten.I j.s.next.B o false at h
    change y ∈ Ten.I j.s.next.B c true
    rw [Ten.in_I] at h ⊢
    rw [abs_le] at co
    simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢
    omega
  have pair : Twenty.paired j.r j.h o a u t := by
    have slots := p.budget
    refine ⟨?_,live,next,?_⟩
    · rcases first with eq|⟨warm,go⟩
      · have az : a = 0 := le_zero_iff.mp (au.trans eq.le)
        subst u
        split
        · rfl
        · rename_i h
          exact (h ⟨az,live⟩).elim
      split
      · rename_i h
        exact (warm.ne' h.1).elim
      exact go
    · change t ≤ a+2*j.s.next.high
      rify at slots price cost pos stop ⊢;linarith only [slots,price,cost,pos,stop]
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular (j.guarded_handover (Assembly.receiver.room g) p.actual)
  exact ⟨⟨o,a,u,t,clear,pair,Twenty.snapshot j.r j.h j.gridline safe clear pair⟩,rfl,rfl,rfl,whole⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
