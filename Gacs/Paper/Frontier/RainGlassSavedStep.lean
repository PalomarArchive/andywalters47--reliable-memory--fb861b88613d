module

public import Gacs.Paper.Frontier.RainGlassQuiet

/-! No age restriction on a latent intermediary. Each permitted present transition preserves the recorded word. -/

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
theorem savedStep (step : PhysicalRead j.A x q t)
    (old : (j.data x q).kind ≠ .vac) (new : (j.data x t).kind ≠ .vac)
    (cond : Settled (j.data x q)) (d : Bool) :
    (Caller.bank a.frame j.n (j.h x t)).narrow (Slot.box Slot.util d) =
    (Caller.bank a.frame j.n (j.h x q)).narrow (Slot.box Slot.util d) := by
  let y := Caller.Field.portsAt a.frame j.n (Caller.Field.readAt a j x q)
  obtain ⟨aux,adv,cross,cut,⟨faceOld,banked⟩,bits⟩ := exactPorts a step.called old new
  have head : y.center.head = Live.face (j.data x q) (Caller.bank a.frame j.n (j.h x q)).fresh := faceOld
  let cfg : Live.Config := ⟨.guarded,305,aux⟩
  have k : Slot.box Slot.util d < Live.Ribbon.count := by cases d <;> decide
  refine (bits _ k).trans (Eq.trans ?_ (congrArg (fun u : Memory => u.narrow (Slot.box Slot.util d)) banked))
  change (issueWith _ j.s cfg y cross adv).mail.narrow _ = y.center.old.narrow _
  rcases cond with idle|⟨mem,early|late⟩|⟨mem,young⟩
  · have m : y.center.head.member = false := by
      rw [head];exact decide_eq_false (show (j.data x q).kind ≠ .member by rw [idle];decide)
    refine blankUtil j.s cfg y cross adv m (Or.inl ?_) d
    rw [head]
    change decide (j.data x q).kind.live = false ∧ decide ((j.data x q).kind = .germ) = false
    rw [idle];decide
  · have m : y.center.head.member = false := by rw [head];exact decide_eq_false mem
    exact blankUtil j.s cfg y cross adv m (Or.inr (by rw [head];exact early)) d
  · have m : y.center.head.member = false := by rw [head];exact decide_eq_false mem
    have eq : y.center.head.age = posAge j x q := by rw [head];rfl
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
    exact Start.LiftSlot.finishing (s:=j.s) (x:=y) cfg cross adv m inactive done d
  · have cleared : cross = false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      have last : (j.data x q).core.val.age.val = j.s.U - 1 := cut hc
      obtain ⟨_,_,a₁,b,c,e⟩ := stages j.s
      have strict : j.s.U - 1 < j.s.compute := last ▸ young
      omega
    rw [cleared]
    have m : y.center.head.member = true := by rw [head];exact decide_eq_true mem
    exact Start.LiftSlot.fresh (s:=j.s) cfg y adv rfl m (by rw [head];exact young) d

end
end Gacs.Paper.Frontier.Cradle.Glass


