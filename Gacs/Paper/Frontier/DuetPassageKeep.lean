module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageStory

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

/-- Once the two members have been joined, they are still joined
at any later test. On a short new life this follows from the
actual activation instead of the elapsed-time bound. -/
theorem meetingKept (R : Lane (g:=g) j o (near j.A x D) a b)
    (start : beginRim j.s a ≤ w) (warm : w+100*j.s.high ≤ c)
    (cv : c ≤ v) (done : v ≤ b) (left : MemberRun j.A x w v)
    (right : MemberRun j.A (near j.A x D) c v)
    (here : belonging j.A o (near j.A x D) c)
    (met : j.contact x D c) : j.contact x D v := by
  have early : w+2*j.s.high+41*j.s.high ≤ c := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans warm
  have sc := le_self_add.trans early
  have wc := le_self_add.trans sc
  have aw := le_self_add.trans start
  have old (held : ∀ z ∈ Set.Icc (w+2*j.s.high) c, belonging j.A o (near j.A x D) z) :
      j.contact x D v := by
    have joined := R.run (aw.trans le_self_add) sc (cv.trans done) (fun z h => (held z h).2)
    exact Lasting.permanent (Sprout.funds j) (left.during le_self_add (sc.trans cv) le_rfl)
      (joined.paste right) early cv met
  rcases R.story (start.trans wc) (cv.trans done) here with past|⟨u,t,d,born⟩
  · exact old fun z h => past z ⟨start.trans (le_self_add.trans h.1),h.2⟩
  rcases le_total t (w+2*j.s.high) with before|after
  · exact old fun z h => born.kept z ⟨before.trans h.1,h.2⟩
  have au : a ≤ u := le_self_add.trans born.first.le
  have at' := au.trans born.prior.le
  have young := R.run at' born.latest (cv.trans done) (fun z h => (born.kept z h).2)
  obtain ⟨count,dim⟩ := wake_dates (Sprout.funds j) (born.latest.trans cv)
    (R.covered.narrow au done) born.prior born.early born.grant (born.kept _ ⟨le_rfl,born.latest⟩).2
  have pair (z) (e : z ∈ Set.Icc c v) :=
    contact_test (left.live z ⟨wc.trans e.1,e.2⟩) (right.live z e) (left.tests _ ⟨wc.trans e.1,e.2⟩)
  exact (pair v ⟨cv,le_rfl⟩).mp (seam_locked (Sprout.funds j) left
    (young.paste right) after born.change count dim ⟨born.latest,cv⟩ ((pair c ⟨le_rfl,cv⟩).mpr met))

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

