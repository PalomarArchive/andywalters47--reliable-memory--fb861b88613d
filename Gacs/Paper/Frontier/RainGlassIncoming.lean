module

public import Gacs.Paper.Frontier.RainGlassIncomingGoal

/-! Both kinds of birth use an actual settled row with accepted content. The date0 branch uses the narrow guard. The only local induction input to this step is startBirth. -/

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

open WorkBand.Cycle
theorem entryAt : DateGoal := by
  intro g j init x t event
  have hand := j.guarded_handover (Assembly.receiver.room g) init
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular hand
  have ok (ev : found j.r j.h x t) {a : Time} {mode : Bool}
      (clean : Twenty.guarded j.r j.h x a mode) (lo : a ≤ t) (hi : t ≤ a+2*j.s.next.high) :
      Entry j x t := by
    obtain ⟨prior,live,prev,eq⟩ := ev
    have sw : switch (decoded j.r j.h) x t := by
      refine Or.inr ⟨_,prev,?_⟩
      intro e
      exact live (e ▸ j.U.L.vacancy.empty)
    have actual := capture_at_switch j.r j.h j.gridline live sw
      (read_prior j.r j.h safe clean lo hi)
    exact ⟨actual.1,prior.2.1,eq ▸ live⟩
  rcases event with ⟨time,early,hit⟩|⟨a,opening,newAt,hit⟩
  · have bound : t ≤ 0+2*j.s.next.high := by rw [zero_add,two_mul];exact time.trans le_self_add
    exact ok hit (mode:=true) (early 0 zero_le bound) zero_le bound
  exact ok hit opening (le_self_add.trans newAt.2.1.1.le) newAt.2.2

/-- A birth is a first capture. -/
def _root_.Gacs.Paper.Frontier.Stage.Born.first {g : Goal} {j : MachineStage g} (e : j.Born) (init : j.startBirth) : j.New where
  x := e.x
  a := e.a
  v := e.v
  wideAt := .of e.guard
  late := e.newAt.2.1.1
  soon := e.newAt.2.2
  cap := (entryAt g j init e.x e.v (.inr ⟨e.a,Twenty.direct j.r j.h e.guard,e.newAt,e.hit⟩)).1
  old := e.hit.2.2.1

theorem prePlay : PrePlayGoal := by
  intro dry scar
  have common (g : Goal) (j : MachineStage g) (init : j.startBirth)
      (seen : MailTime.seen g j) (x : ℤ) (t : Time) (ev : Demand g j x t) :
      ∃ b, signedAt g j x t b := by
    have entry := entryAt g j init x t ev
    by_cases pure : Dry g j x t
    · obtain ⟨b,u,w,row,timing,road⟩ := dry g j init seen x t ev entry pure
      exact ⟨_,signed g j row timing road⟩
    exact scar g j init seen x t ev entry pure
  refine ⟨Cradle.read.1 (fun g j init seen _ x t hit _ =>
    common g j init seen x t (Or.inl hit)),?_⟩
  intro g j init seen e
  obtain ⟨b,tape⟩ := common g j init seen e.x e.v (Or.inr ⟨e.a,Twenty.direct j.r j.h e.guard,e.newAt,e.hit⟩)
  have eq := e.hit.2.2.2.trans (foundWord g j e.x e.v b tape)
  unfold Newborn.Impression
  rw [eq]
  rfl

end
end Gacs.Paper.Frontier.Cradle.Glass

