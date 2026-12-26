module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageFatal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

/-- Support is required only while this site is actually occupied. -/
def stands (j : MachineStage g) (o x : ℤ) (D : Bool) (a b : Time) :=
  ∀ z ∈ Set.Icc a b, belonging j.A o x z → joining (g:=g) j o x D z

/-- A supported inner member that meets the held outer one has
both sides supported at any candidate final command. -/
theorem protectedAt (R : Lane (g:=g) j o (near j.A x D) a b)
    (aw : a ≤ w) (vb : v ≤ b)
    (sh : stands (g:=g) j o (near j.A x D) D w v) (date : u ∈ Set.Icc w v)
    (here : belonging j.A o (near j.A x D) u) (outside : Seventeen.member j.A x u)
    (met : j.contact x D u) :
    braced (Seventeen.neighborsAt j.A (near j.A x D) u) := by
  have inner := sh _ date here
  refine secure (R.covered.check (.inl rfl) (aw.trans date.1) (date.2.trans vb))
    inner.2 inner.1.2 (opposite_contact.mpr met) ?_
  rwa [opposite_pitch]

/-- Correctly held inner supports propagate to a contact even if
the inner member had an outstanding decision before the meeting. -/
theorem prevent (R : Lane (g:=g) j o (near j.A x D) a b)
    (start : beginRim j.s a ≤ w) (warm : w+100*j.s.high ≤ c)
    (cv : c ≤ v) (done : v ≤ b) (left : MemberRun j.A x w v)
    (sh : stands (g:=g) j o (near j.A x D) D w v)
    (atC : joining (g:=g) j o x D c) :
    MemberRun j.A (near j.A x D) c v := by
  have aw := le_self_add.trans start
  have wc := le_self_add.trans warm
  apply R.run (aw.trans wc) cv done
  intro z hz
  by_contra lost
  obtain ⟨d,cd,dz,sw,gone,held⟩ := firstExit j.ground.regular.right
    j.ground.regular.finite (x:=near j.A x D)
    (P:=fun m => (j.A.F m).kind = .member) hz.1 atC.1.2 lost
  have dv := dz.trans hz.2
  obtain ⟨p,u,wp,pc,pu,read,bill,arc⟩ :=
    R.fatal start warm cd (dv.trans done) sw gone atC.1 (fun _ h => held _ h.1 h.2)
  have up := le_self_add.trans pu
  have wu := wp.trans up
  have uv := read.before.le.trans dv
  have here := arc _ ⟨up,read.before⟩
  have met : j.contact x D u := by
    rcases lt_or_ge u c with h|h
    · have short := cd.trans read.short
      exact lastRead (left.during wp pc cv)
        (R.run (aw.trans wp) pc (cv.trans done)
          (fun _ k => (arc _ ⟨k.1,k.2.trans_lt cd⟩).2))
        pu h short.le bill (fun _ k => read.held _ k.1 (k.2.trans_lt cd)) atC.2
    exact meetingKept R start warm h (uv.trans done)
      (left.during le_rfl wu uv)
      (R.run (aw.trans wc) h (uv.trans done)
        (fun _ k => held _ k.1 (k.2.trans_lt read.before))) atC.1 atC.2
  exact (R.young _ ⟨aw.trans wu,uv.trans done⟩ here read gone).2
    (protectedAt R aw done sh ⟨wu,uv⟩ here (left.live _ ⟨wu,uv⟩) met)

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

