module

public import Gacs.Paper.Uniform.LiveLocalQuietPort
public import Gacs.Paper.Frontier.DuetInkOuter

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


namespace Storage
open Live.Desk.Wave.LocalCopy

/-- The receiver's only payload-era command that can overwrite a
nonmember's utility rails is the final colour job. This includes
arbitrary in-flight couriers and both values of the March pulse. -/
def ReserveGoal : Prop :=
  ∀ {s : Level} (cfg : Live.Config) (y : Ten.Input View) (cross adv : Bool),
    let vis : Visit := ⟨s,y.center.head.addr,cfg.setup⟩
    y.center.head.member = false → Rain.due vis y.center.head = false →
    (y.center.head.germ = true → innerAddr s y.center.head.addr →
      s.process ≤ y.center.head.age → ¬ finalCall vis (y.center.head.age-s.process)) →
    ∀ d, (issueWith Emergence.program s cfg y cross adv).mail.narrow (Slot.box Slot.util d) =
      y.center.old.narrow (Slot.box Slot.util d)

end Storage

end
end Gacs.Paper.Frontier.Cradle.Glass

