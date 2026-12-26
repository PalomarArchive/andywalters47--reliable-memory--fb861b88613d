module

public import Gacs.Paper.Frontier.RainGlassClockGoal

/-! Each required age has a first time, and the real call can only leave a later age behind. -/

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


theorem reach (row : Studio j o u v₀ b) (site : i < j.s.Q)
    (low : Rain.base j.s < k) (high : k ≤ Rain.base j.s + 1600*j.s.Q) :
    ∃ t, Enter (a:=a) j o u v₀ i k t ∧
      ∃ q, u < q ∧ PhysicalRead j.A (pitch j o i) q t ∧ tickAt j (pitch j o i) q + 1 = k := by
  let age := Rain.base j.s + 5*(k-Rain.base j.s)-1
  obtain ⟨v,t,startAt,endAt,call,first⟩ :=
    Splice.moment j row site (k:=age) (by unfold age;omega) (by unfold age;omega)
  refine ⟨t,⟨startAt.trans call.paid.before,endAt,?_,?_⟩,v,startAt,call.paid,?_⟩
  · unfold tickAt
    rw [call.next]
    unfold Rain.clock age
    omega
  · intro q date
    have src := first q date
    unfold age at src
    unfold tickAt Rain.clock
    omega
  unfold tickAt
  rw [call.age]
  unfold Rain.clock age
  omega

theorem enter : EnterGoal := by
  intro g K a δ j o b u v₀ row i site k low high
  obtain ⟨t,h,_⟩ := reach (a:=a) row site low high
  exact ⟨t,h⟩

theorem rawOrder (row : Studio j o u v₀ b) (site : i < j.s.Q) (begin₀ : u ≤ q)
    (l : q ≤ t) (endAt : t ≤ v₀) :
    posAge j (pitch j o i) q ≤ posAge j (pitch j o i) t := by
  let y := pitch j o i
  by_contra bad
  obtain ⟨z,after,limit,fired,lost,kept⟩ := Seventeen.firstExit
    (x:=y) (P:=fun w => posAge j y q ≤ (j.cell w).2.core.val.age.val)
    j.ground.regular.right j.ground.regular.finite l le_rfl bad
  obtain ⟨w,act,step,_,_⟩ :=
    Splice.read j row site z ⟨begin₀.trans_lt after,limit.trans endAt⟩ fired
  apply lost
  have old : posAge j y q ≤ posAge j y w := by
    rcases le_total q w with yes|no
    · exact kept _ yes act.before
    exact le_of_eq (congrArg (fun w => (j.cell w).2.core.val.age.val) (act.held _ no after))
  exact old.trans step

theorem ordered : OrderGoal := by
  intro g K a δ j o b u v₀ row i site q t begin₀ l endAt
  have h := rawOrder (a:=a) row site begin₀ l endAt
  unfold tickAt Rain.clock
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass

