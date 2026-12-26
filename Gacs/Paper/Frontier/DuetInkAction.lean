module

public import Gacs.Paper.Frontier.DuetReserve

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


/-- Outside the earlier inner-germ work and the delayed colour poll,
a live nonmember leaves both physical Util rails untouched. -/
theorem outerPaid (step : PhysicalRead j.A x q t)
    (live : (j.data x q).kind.live) (mem : (j.data x q).kind ≠ .member)
    (safe : ¬Exposure (a:=a) j o x q t)
    (later : Rain.base j.s ≤ posAge j x q →
      Rain.base j.s + 8000*j.s.Q ≤ posAge j x q) (d : Bool) :
    (Caller.bank a.frame j.n (j.h x t)).narrow (Slot.box Slot.util d) =
    (Caller.bank a.frame j.n (j.h x q)).narrow (Slot.box Slot.util d) := by
  have old := live.1
  have new : (j.data x t).kind ≠ .vac := (j.physical _ _ _ step.called).remains live
  by_cases early : posAge j x q < j.s.process
  · exact savedStep step old new (.inr (.inl ⟨mem,.inl early⟩)) d
  let y := Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x q)
  obtain ⟨aux,adv,cross,cut,⟨faceOld,banked⟩,bits⟩ := exactPorts a step.called old new
  have head : y.center.head = Live.face (j.data x q) (Caller.bank a.frame j.n (j.h x q)).fresh := faceOld
  let cfg : Live.Config := ⟨.guarded,305,aux⟩
  have k : Slot.box Slot.util d < Live.Ribbon.count := by cases d <;> decide
  refine (bits _ k).trans (Eq.trans ?_ (congrArg (fun u : Memory => u.narrow (Slot.box Slot.util d)) banked))
  change (issueWith _ j.s cfg y cross adv).mail.narrow _ = y.center.old.narrow _
  have m : y.center.head.member = false := by rw [head];exact decide_eq_false mem
  have eq : y.center.head.age = posAge j x q := by rw [head];rfl
  let vis : Visit := ⟨j.s,y.center.head.addr,cfg.setup⟩
  have off : Rain.due vis y.center.head = false := by
    unfold Rain.due
    have silent : ¬(Rain.base vis.s ≤ y.center.head.age ∧
        y.center.head.age < Rain.base vis.s + 8000*vis.s.Q) := by
      rw [eq]
      exact fun h => h.2.not_ge (later h.1)
    rw [decide_eq_false silent,Bool.and_false]
  by_cases late : j.s.process + Start.LiftSlot.elapsed vis ≤ y.center.head.age
  · exact Start.LiftSlot.finishing (s:=j.s) (x:=y) cfg cross adv m off late d
  refine Storage.reserve (s:=j.s) cfg y cross adv m off ?_ d
  intro germ inner before active
  unfold vis at late
  rw [head] at late germ inner active
  exact safe (.inr (.inr ⟨of_decide_eq_true germ,inner,le_of_not_gt early,lt_of_not_ge late,active⟩))

end
end Gacs.Paper.Frontier.Cradle.Glass

