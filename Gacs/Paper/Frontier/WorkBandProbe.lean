module

public import Gacs.Paper.Frontier.WorkBandStrip
public import Gacs.Paper.Frontier.InstalledCore

/-! G, I, J → F. The physical work tape, its actual sample times,
and the two guarded computation obligations on a pass of an installed
program. The reset contents remain a separate obligation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


def portTape {M : Nine.Computer} (eq : M = Uniform.device) (P : Tower) (n : ℕ) :
    (P.floor n).S → Nine.Full M.work :=
  eq.symm ▸ scan P n

namespace Pass
variable (g : Pass j o lo hi pivot r)
include g

variable {e : j.Task} {f : Frame j.s j.U}

theorem execute {M : Nine.Computer} (eq : M = Uniform.device)
    (rule : D.program.rules = (machine v).rules Template.calls)
    (cover : g.Inside e) (cost : 3*f.time ≤ j.s.Q) (text : Nine.Bits)
    (boot : ∀ x, Uniform.closed f.space x →
      portTape eq D.toTower j.n (g.feed e 0 x) =
        Nine.setup (Nine.bigger M.work) (Nine.letters text) f.space x) :
    let η := fun t x => portTape eq D.toTower j.n (g.feed e t x)
    (∀ k x, Uniform.closed f.space x →
      Uniform.PendingRead.now M η k x) ∧ Uniform.windows M f.space η f.time g.stop := by
  subst M
  apply g.activity f.width cost (g.fromStrip f.width cover) rule
  intro x c h
  have b := boot x c
  unfold Uniform.inner at h
  rw [Nine.setup,ite_eq_right h] at b
  exact b

def probe (eq : D.program.machine = Uniform.device) (e : j.Task) (f : Frame j.s j.U)
    (arg : Ten.Input j.U.S) (out : j.U.S) : Probe j :=
  ⟨e,f,portTape eq D.toTower j.n,⟨arg,out,g.dates,g.stop⟩⟩

theorem running (eq : D.program.machine = Uniform.device)
    (rule : D.program.rules = (machine v).rules Template.calls)
    (cover : g.Inside e) (cost : 3*f.time ≤ j.s.Q)
    (arg : Ten.Input j.U.S) (out : j.U.S) :
    let z := g.probe eq e f arg out
    z.starts → z.ticks ∧ z.service := by
  intro z boot
  exact g.execute eq rule cover cost z.text boot

end Pass

variable (owner : Installation) (goal : Goal)

theorem computer_eq : (owner.design goal).program.machine = Uniform.device := by
  rw [owner.fixed]
  rfl

def workTape (n : ℕ) : (owner.design goal).Tape n :=
  portTape (computer_eq owner goal) (owner.design goal).toTower n

theorem full_price (n : ℕ) :
    3*(owner.frame goal n).time ≤ ((owner.design goal).lev n).Q :=
  (Uniform.Fabric.paid ((machine (owner.instructions goal)).rules Template.calls)
    (owner.design goal).coefficient ((owner.design goal).lev n) ((owner.design goal).slots n)
    ((owner.design goal).affordable n) (owner.resources goal) (owner.funds goal)).2

/-- At every level of the installed tower, given a covered passage
and the actual reset word, the required steps and the full cost in
service windows follow for any of the three rounds. -/
theorem installed {j : Stage (owner.design goal) goal.val} (g : Pass j o lo hi pivot r)
    (e : j.Task) (cover : g.Inside e) (arg : Ten.Input j.U.S) (out : j.U.S) :
    let z := Probe.mk e (owner.frame goal j.n) (workTape owner goal j.n)
      ⟨arg,out,g.dates,g.stop⟩
    z.starts → z.ticks ∧ z.service := by
  apply g.running (computer_eq owner goal) (v:=owner.instructions goal) _ cover
    (full_price owner goal j.n) arg out
  rw [owner.fixed]
  rfl

end
end Gacs.Paper.Frontier.WorkBand
