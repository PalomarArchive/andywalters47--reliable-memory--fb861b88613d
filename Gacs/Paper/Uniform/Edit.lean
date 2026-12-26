module

public import Gacs.Paper.Uniform.Changes

/-! I → Upper.emit. A change is a choice among four emitted
fields of Control.Edit. The guard is computed once in the
syntax of each projected field and the old triple stays fixed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Control (Edit)
open scoped Classical Control
noncomputable section

structure Change (d : ℕ) (v : ∀ x : Sample, Edit x.s) where
  core : Block d (fun x => Binary.cell x.s) (fun x => (v x).core.val)
  death : Block d (fun _ => Binary.timer p₁) (fun x => (v x).death)
  passive : Num d (fun x => (v x).passive.val)
  healing : Num d (fun x => (v x).healing.val)

namespace Change
variable {d k : ℕ} {u v : ∀ x : Sample, Edit x.s}

def widen (a : Change d u) (h : d ≤ k := by decide) : Change k u :=
  ⟨a.core.widen h,a.death.widen h,a.passive.widen h,a.healing.widen h⟩

def rename (a : Change d u) (e : ∀ x, u x = v x) : Change d v :=
  (funext e) ▸ a

def select {p : Sample → Prop} [DecidablePred p] (c : Gate d p)
    (f : ∀ x : Sample, Edit x.s → ℕ)
    (a : Num d (fun x => f x (u x))) (b : Num d (fun x => f x (v x))) :
    Num (d+2) (fun x => f x (if p x then u x else v x)) :=
  (choose c a b).rename (fun x => (apply_ite (f x) _ _ _).symm)

def branch {p : Sample → Prop} [DecidablePred p] (c : Gate d p) (a : Change d u) (b : Change d v) :
    Change (d+2) (fun x => if p x then u x else v x) where
  core := select (u := u) (v := v) c (fun x t => numberOf (Binary.cell x.s) t.core.val)
    a.core b.core
  death := select (u := u) (v := v) c (fun _ t => numberOf (Binary.timer p₁) t.death)
    a.death b.death
  passive := select (u := u) (v := v) c (fun _ t => t.passive.val) a.passive b.passive
  healing := select (u := u) (v := v) c (fun _ t => t.healing.val) a.healing b.healing

end Change

abbrev since (x : Sample) := x.seen.center.2.death

def moved (x : Sample) : Timer p₁ :=
  ⟨(since x).dying || (waitStep true (since x).wait).1,(waitStep true (since x).wait).2⟩

def chargeTimer (x : Sample) : Timer p₁ :=
  if Control.charged x.seen then moved x else fresh p₁

def expire : Gate 76 (fun x => killNow (since x) = true) :=
  (Bit.and (timerIn none).dying.widen
    (fires (fun x => (since x).wait) (Bit.pure true) (timerIn none).wait)).yes.widen

def movedView : TimerView 76 moved :=
  let w := (timerIn none).wait
  ⟨Bit.or (timerIn none).dying.widen (fires (fun x => (since x).wait) (Bit.pure true) w),
    (tick (fun x => (since x).wait) (Bit.pure true) w).widen⟩

variable (c : Gate 115 (fun x => Control.charged x.seen))

def chargedClock : TimerView 117 chargeTimer :=
  ⟨(Bit.ite c movedView.dying.widen (Bit.pure false)).rename
      (by intro x; dsimp only [chargeTimer]; split_ifs <;> rfl),
    (choose c movedView.wait.widen (Num.lit p₁)).rename
      (by intro x; rw [chargeTimer]; split_ifs <;> rfl)⟩

def timer : Block 123 (fun _ => Binary.timer p₁) chargeTimer :=
  TimerView.pack (d := 109) _ (chargedClock c)

def stoppedTimer : Block 123 (fun _ => Binary.timer p₁)
    (fun x => ⟨true,(chargeTimer x).wait⟩) :=
  TimerView.pack (d := 109) _ ⟨Bit.pure true,(chargedClock c).wait⟩

def retire {t : Sample → Timer p₁} (clock : Block 123 (fun _ => Binary.timer p₁) t) :
    Change 129 (fun x => Control.retired x.seen (t x)) :=
  ⟨retiredCell.widen,clock.widen,Num.lit p₁,Num.lit 0⟩

def advance : Change 129 (fun x => Control.proceed x.seen (chargeTimer x)) :=
  ⟨updatedCell,(timer c).widen,(localIn none).passive.widen,controlHealing.widen⟩

def checkpoint : Change 131 (fun x => Control.finish x.seen (chargeTimer x)) :=
  Change.branch terminal.widen
    (retire (t := fun x => ⟨true,(chargeTimer x).wait⟩) (stoppedTimer c))
    (v := fun x => ⟨Control.finishCore x.seen,chargeTimer x,x.seen.center.2.passive,
      (Control.controlStep x.seen).1⟩)
    ⟨finishCell.widen,(timer c).widen,(localIn none).passive.widen,controlHealing.widen⟩

/-- The two-stage announcement and death precede the turnover.
On a cancellation the clock is fresh. -/
def living (e : Gate 115 (fun x => Control.ending x.seen)) :
    Change 135 (fun x => Control.living x.seen) :=
  (Change.branch (Gate.and c expire.widen).widen
    ((retire (t := since) (watchIn none).death.widen).widen (k := 133))
    (Change.branch e.widen (checkpoint c) (advance c).widen)).rename (by
      intro x
      simp only [Control.living,Control.timerOut,Fourteen.next,chargeTimer,moved,since]
      split_ifs <;> first | rfl | simp_all)

end
end Gacs.Paper.Uniform.Template
