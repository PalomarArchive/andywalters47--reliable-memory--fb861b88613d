module

public import Gacs.Paper.Frontier.ReceiptReverseLead

/-! §18.1. A sender's own mobile label can first appear only by a post from empty. The observation may be pending across the analysis cut by up to one upper dwell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

local notation "L" => lane A axis takeAt
structure Birth (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (i : ℤ) (p : Token) (u t : Time) : Prop where
  home : p.home = i
  began : PhysicalRead A (axis i) u t
  step : switch A.h (axis i) t
  vacant : lane A axis takeAt u i = none
  mark : lane A axis takeAt t i = some p

variable (run : Service A axis takeAt lo hi q)
include run

theorem ownFromEmpty (on : 0 ≤ i ∧ i < q) (atHome : p.home = i)
    (low : lo ≤ u) (last : t ≤ hi) (read : PhysicalRead A (axis i) u t)
    (off : L u i ≠ some p) (mark : L t i = some p) : L u i = none := by
  rcases (run.step i on.1 (by omega) u t low last read).causes with shift|post|hold
  · rcases shift.source _ mark with prev|held
    · have := ((run.legal u ⟨low,read.before.le.trans last⟩) prev).passed
      omega
    exact False.elim (off held.1)
  · exact post.1
  exact False.elim (off (hold.stays.symm.trans mark))

theorem bornAfter {d : Time} (on : 0 ≤ i ∧ i < q) (atHome : p.home = i)
    (low : lo+A.M.P.upper ≤ d) (before : d ≤ t) (last : t ≤ hi)
    (off : L d i ≠ some p) (mark : L t i = some p) :
    ∃ u v, lo ≤ u ∧ d < u+A.M.P.upper ∧ v ∈ Set.Ioc d t ∧
      Birth A axis takeAt i p u v ∧ ∀ r ∈ Set.Ico d v, L r i ≠ some p := by
  obtain ⟨u,v,dv,vt,recent,call,old,new,real,prior⟩ :=
    broke (run.run i on.1 (by omega)) (ack:=fun z => takeAt i z = some p)
      (le_self_add.trans low) off before last mark
  have early := (lt_of_add_lt_add_right (low.trans_lt recent)).le
  exact ⟨u,v,early,recent,⟨dv,vt⟩,⟨atHome,call,real,
    ownFromEmpty run on atHome early (vt.trans last) call old new,new⟩,prior⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


