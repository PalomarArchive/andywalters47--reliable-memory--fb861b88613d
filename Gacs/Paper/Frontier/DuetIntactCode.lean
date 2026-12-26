module

public import Gacs.Paper.Frontier.DuetWriterGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

/-- Follow each physical pitch before existentially forgetting
the location of the damage. No extra stripe allowance is consumed. -/
theorem intactCode : IntactCodeGoal := by
  intro g j o u v₀ h b a row timing dry
  apply Ribbon.installed
  intro f k
  let i := Scalar.index j.s f.val k.val
  have site : i < j.s.Q := Scalar.inside a.scale f k
  have clear (n : ℕ) (on : n < j.s.Q) : Span (a:=a) j (pitch j o n) v₀ h := by
    refine ⟨dry.range,dry.held n on,dry.seen n on,?_⟩
    intro t span
    exact (dry.whole row span on).early (span.2.trans_lt dry.soon)
  have mark := (row.live v₀ ⟨row.inside.le,le_rfl⟩ i site).1
  have kept := relay a j (clear i site) mark.former (row.high i site) (Scalar.rail j.s f)
  unfold Ribbon.sites
  rw [dite_eq_left (show Scalar.index (a.frame.lev j.n) f.val k.val < (a.frame.lev j.n).Q from site)]
  change (Ribbon.atSite a.frame j.n (j.h (Splice.pitch j o i) h)).narrow (Slot.box Slot.util (Scalar.rail j.s f)) = _
  have link := congrFun (Caller.narrow (P:=a.frame) (n:=j.n)
    (j.h (Splice.pitch j o i) h)).symm (Slot.box Slot.util (Scalar.rail j.s f))
  exact link.trans (kept.trans (dated a j row timing f k))

#print axioms intactCode

end
end Gacs.Paper.Frontier.Cradle.Glass

