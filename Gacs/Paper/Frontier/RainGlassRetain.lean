module

public import Gacs.Paper.Frontier.RainGlassIssued
public import Gacs.Paper.Frontier.RainGlassAfter

/-! A committed rail survives every actual last germ call, including conversion, and each early member call. -/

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
theorem retain : RetainGoal := by
  intro g K a δ j x q t step live cond d
  let y := Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x q)
  rcases cond with ⟨mem,late⟩|⟨mem,early⟩
  · obtain ⟨aux,adv,cross,⟨faceOld,banked⟩,bits⟩ := issued a j.n step.called live
    have head : y.center.head = Live.face (j.data x q) (Caller.bank a.frame j.n (j.h x q)).fresh := faceOld
    have m : y.center.head.member = false := by rw [head];exact decide_eq_false mem
    have eq : y.center.head.age = posAge j x q := by rw [head];rfl
    let cfg : Live.Config := ⟨.guarded,305,aux⟩
    let vis : Visit := ⟨j.s,y.center.head.addr,cfg.setup⟩
    have inactive : Rain.due vis y.center.head = false := by
      unfold Rain.due
      have off : ¬(Rain.base vis.s ≤ y.center.head.age ∧
          y.center.head.age < Rain.base vis.s + 8000*vis.s.Q) :=
        fun h => (eq.symm ▸ late : Rain.base j.s + 8000*j.s.Q ≤ y.center.head.age).not_gt h.2
      rw [decide_eq_false off,Bool.and_false]
    have funds : 400000000 ≤ j.s.plan.R := Stage.Pending.room_of_width j.s a.margins.smallGap
    have done : j.s.process + Start.LiftSlot.elapsed vis ≤ y.center.head.age :=
      (after a.scale funds vis rfl rfl).trans (eq.symm ▸ late)
    have k : Slot.box Slot.util d < Live.Ribbon.count := by cases d <;> decide
    have kept := Start.LiftSlot.finishing (s:=j.s) (x:=y) cfg cross adv m inactive done d
    exact (bits _ k).trans (kept.trans (congrArg (fun u : Memory => u.narrow (Slot.box Slot.util d)) banked))
  · have active : (j.data x q).kind.live := by rw [mem];decide
    obtain ⟨_,_,_,_,_,_⟩ := stages j.s
    have young : (j.data x q).core.val.age.val < j.s.compute := early
    obtain ⟨head,_,banked,aux,adv,full⟩ := clipped a j step active live (by
      obtain ⟨_,_,a₁,b,c,e⟩ := stages j.s
      omega)
    have faceOld : y.center.head = Live.face (j.data x q) y.center.old.fresh := head
    have m : y.center.head.member = true := by rw [faceOld];exact decide_eq_true mem
    have done : y.center.head.age < j.s.compute := by rw [faceOld];exact early
    have kept := Start.LiftSlot.fresh (s:=j.s) ⟨.guarded,305,aux⟩ y adv rfl m done d
    exact (congrFun full _).trans (kept.trans (congrArg (fun u : Memory => u.narrow (Slot.box Slot.util d)) banked))

end
end Gacs.Paper.Frontier.Cradle.Glass

