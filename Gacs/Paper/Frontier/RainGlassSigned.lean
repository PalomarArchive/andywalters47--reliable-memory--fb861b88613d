module

public import Gacs.Paper.Frontier.RainGlassRelay

/-! Every participating pitch has completed the tally at one common date. Two exceptions can be discarded when its physical value is read through the actual receiver. -/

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

theorem dated : DatedGoal := by
  intro g K a δ j o b u v₀ row timing f k i
  have site : i < j.s.Q := Scalar.inside a.scale f k
  let t := printAt (a:=a) j o u v₀ i
  obtain ⟨enter,known⟩ := printed a j row timing f k
  have mark := (row.live t ⟨enter.1.le,enter.2.1⟩ i site).1
  have high : Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) t := by
    have gate : tickAt j (pitch j o i) t = finishAge j.s := enter.2.2.1
    unfold tickAt Rain.clock finishAge at gate
    omega
  have path : Span (a:=a) j (pitch j o i) t v₀ := by
    refine ⟨enter.2.1,fun r e => ?_,fun r e => ?_,fun r e mem => ?_⟩
    · exact (row.live r ⟨enter.1.le.trans e.1,e.2⟩ i site).1.live
    · exact row.clear i site r ⟨enter.1.le.trans e.1.le,e.2⟩
    exact ((row.live r ⟨enter.1.le.trans e.1,e.2⟩ i site).1.former mem).elim
  exact (relay a j path mark.former high _).trans known

theorem signed : SignedGoal := by
  intro g j o b u v₀ h a row timing road
  obtain ⟨bad,clear⟩ := road
  refine ⟨bad,?_⟩
  intro f k i ne
  by_contra away
  have miss : ∀ z, i < bad z ∨ bad z+21 ≤ i := by
    intro z
    by_cases e : i < bad z
    · exact Or.inl e
    exact Or.inr (le_of_not_gt (fun l => away ⟨z,le_of_not_gt e,l⟩))
  have site : i < j.s.Q := Scalar.inside a.scale f k
  have mark := (row.live v₀ ⟨row.inside.le,le_rfl⟩ i site).1
  have kept := relay a j (clear i site miss) mark.former (row.high i site) (Scalar.rail j.s f)
  apply ne
  unfold Ribbon.sites
  rw [dite_eq_left (show i < ((Ribbon.receiver305 g).frame.lev j.n).Q from site)]
  change (Ribbon.atSite a.frame j.n (j.h (Splice.pitch j o i) h)).narrow (Slot.box Slot.util (Scalar.rail j.s f)) = _
  have link := congrFun (Caller.narrow (P:=a.frame) (n:=j.n)
    (j.h (Splice.pitch j o i) h)).symm (Slot.box Slot.util (Scalar.rail j.s f))
  exact link.trans (kept.trans (dated a j row timing f k))

end
end Gacs.Paper.Frontier.Cradle.Glass




