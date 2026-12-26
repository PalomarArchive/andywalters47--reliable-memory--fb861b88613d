module

public import Gacs.Paper.Frontier.RainGlassClock

/-! A stored predicate follows its physical writes. A first bad time has to be caused by one of those writes. -/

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

theorem minAge (row : Studio j o u v₀ b) (site : i < j.s.Q)
    (begin₀ : u ≤ q) {v : Time} (after : q < w) (endAt : w ≤ v₀)
    (act : PhysicalRead j.A (pitch j o i) v w) :
    tickAt j (pitch j o i) q ≤ tickAt j (pitch j o i) v := by
  rcases le_total q v with l|l
  · exact ordered a j row i site q v begin₀ l (act.before.le.trans endAt)
  exact le_of_eq (congrArg (fun w => Rain.clock j.s (j.cell w).2.core.val.age.val) (act.held _ l after))

theorem preserve : PreserveGoal := by
  intro g K a δ j o b u v₀ row i site q t begin₀ l endAt high P init keep
  let y := pitch j o i
  by_contra bad
  obtain ⟨z,after,limit,fired,lost,kept⟩ := Seventeen.firstExit
    (x:=y) (P:=fun w => P (Caller.bank a.frame j.n w).narrow)
    j.ground.regular.right j.ground.regular.finite l init bad
  obtain ⟨w,act,_,_,inside⟩ :=
    Splice.read j row site z ⟨begin₀.trans_lt after,limit.trans endAt⟩ fired
  have old := minAge (a:=a) row site begin₀ after (limit.trans endAt) act
  apply lost
  have late : Rain.base j.s ≤ posAge j (pitch j o i) w := by
    have g := high.trans old
    unfold tickAt Rain.clock at g
    omega
  apply keep w z (inside late).le after limit act
  rcases le_total q w with yes|no
  · exact kept _ yes act.before
  have same : j.h y q = j.h y w := act.held _ no after
  unfold tapeAt at *
  unfold y at same
  rwa [←same]

end
end Gacs.Paper.Frontier.Cradle.Glass


