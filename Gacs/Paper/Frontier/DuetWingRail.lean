module

public import Gacs.Paper.Frontier.DuetWingPhase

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

variable {p₀ : ℕ}

open WorkBand.Cycle.Shelter.Duet
namespace Wing
theorem covered (row : Band j o u v₀ b l) (sync : Sync (a:=a) j o u v₀ l) :
    wordAt (checks j.s) (degree j.s a.degree) (Slot.vote l.val)
      (Ballot.focus (board (a:=a) j o u v₀ l (Ballot.plan j.s l).duration)) =
        Ribbon.canonical a.scale (asleep j.s (inkAt j o v₀)) := by
  have h := writeBack a.scale (asleep j.s (inkAt j o v₀)) _ ((Ballot.bankLimit l).trans (by decide : 30 < 40))
    (placed a j l row sync a.scale) (phase a j l row sync)
  rw [zero_add] at h
  exact h

open Ballot in
theorem rail : HalfRailGoal := by
  intro g₀ K a δ j o b u₀ v₀ u row sync g k
  have out := congrFun (congrFun (covered (a:=a) row sync) g) k
  change Ribbon.wordAt _ _ _ _ g k =
    (binaryCode (n:=checks j.s) (t:=4) (degree j.s a.degree) (header_room j.s a.scale)).encode
      (Stripes.split (scalarInput j.s a.degree (asleep j.s (inkAt j o v₀))) 0) g k at out
  have spot : RS.width (degree j.s a.degree) * g.val + k.val = Scalar.index j.s g.val k.val :=
    congrArg (fun d => d*g.val+k.val) (Height.width j.s a.scale)
  rw [Ribbon.labels a.scale,Ribbon.wordAt,spot] at out
  by_cases h : g.val < checks j.s
  · rw [ite_eq_left h,focus,ite_eq_left (show own (Live.low (Slot.vote u.val)) by
      unfold own Live.low Slot.box Slot.vote;left;simp;omega)] at out
    simp only [Scalar.rail,decide_eq_false (not_not.mpr h)]
    exact out
  rw [ite_eq_right h,focus,ite_eq_left (show own (Live.high (Slot.vote u.val)) by
    unfold own Live.high Slot.box Slot.vote;left;simp;omega)] at out
  simp only [Scalar.rail,decide_eq_true h]
  exact out


end Wing
end
end Gacs.Paper.Frontier.Cradle.Glass

