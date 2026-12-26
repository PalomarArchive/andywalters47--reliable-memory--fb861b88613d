module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ShelterGoal

/-! One reset and actual local service suffice for a committed run.
This argument allows any earlier damage away from those calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Stage.Pending Loading Loading.Post
set_option maxRecDepth 4100
set_option maxHeartbeats 2400000
variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)

open Live.Desk Template Live.Parity
open scoped Template.Eval

theorem fromCalls {p : Plan} {m : ℕ} {v : Literal p m}
    {D : Design} {δ : ℝ} {l : Stage D δ} {f : Frame l.s l.U}
    (η : Rows ℤ l.L.S) (stop : ℕ) (text : Nine.Bits)
    {M : Nine.Computer} (eq : M = Uniform.device)
    (rule : D.program.rules = (machine v).rules Template.calls)
    (boot : ∀ x, Uniform.closed f.space x →
      portTape eq D.toTower l.n (η 0 x) =
        Nine.setup (Nine.bigger M.work) (Nine.letters text) f.space x)
    (all : published D.toTower l.n η f.space)
    (moves : ∃ mark : ℕ → ℕ, mark f.time ≤ stop ∧
     ∀ i < f.time, mark i ≤ mark (i+1) ∧ visits D.toTower l.n η f.space (mark i) (mark (i+1))) :
    let ζ := fun t x => portTape eq D.toTower l.n (η t x)
    (∀ k x, Uniform.closed f.space x → Uniform.PendingRead.now M ζ k x) ∧
    Uniform.windows M f.space ζ f.time stop := by
  subst M
  have edges : walls D.toTower l.n η f.space := by
    intro x c h
    have b := boot x c
    unfold Uniform.inner at h
    rw [Nine.setup,ite_eq_right h] at b
    exact b
  obtain ⟨mark,st,move⟩ := moves
  refine ⟨immediate rule edges all,mark,st,?_⟩
  intro k l
  exact ⟨(move k l).1,WorkBand.paid rule edges all (move k l).2⟩

theorem proper (w : Slice) : j.proper (arg g e w) := by
  let A := Ribbon.receiver305 g
  have words := Ribbon.physical_clean (A.headerWidth j.n) (scanAt A j e.x e.u) (inbox g e w) (pin g e w)
  have home := Ribbon.installedReads (p:=A.frame) (n:=j.n) A.scale (A.headerWidth j.n)
    (Nineteen.block j.s j.L j.h e.x e.u)
  have all : Ten.clean j.U.L (bareArg g e w) := ⟨fun bad => words.1 (Eq.mp (congrArg (fun v => v ∈ j.U.L.bad) home.symm) bad),words.2⟩
  exact ⟨Upper.dress_clean _ all,Upper.tone_dress _ _,Upper.dress_matched _ _⟩

theorem localWork : LocalGoal := by
  intro g j e w init boot all moves
  let z := watch Assembly.receiver g e (report g e w)
  have cfg := Assembly.receiver.uniformAt g j.n
  have clean := proper g e w
  have rule : (Assembly.receiver.design g).program.rules =
      (machine (Assembly.receiver.instructions g)).rules Template.calls := by
    rw [Assembly.receiver.fixed]
    rfl
  obtain ⟨steps,service⟩ := fromCalls (l:=j) (f:=z.f) (rows g e w) w.stop z.text
    (computer_eq Assembly.receiver g) rule boot all moves
  exact ⟨arg_center g e init w,clean,z.heard_of_starts clean.1 boot,steps,service,
    meaning z cfg.1 cfg.2 clean.1 boot steps service rfl⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
