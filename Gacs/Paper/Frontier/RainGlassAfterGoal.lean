module

public import Gacs.Paper.Frontier.RainGlassPrinted

/-! The age at the last vote has exhausted the Lift program. The actual call, including the last age, leaves the printed bits alone on the way to membership. -/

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

def AfterGoal : Prop :=
  ∀ {s : Level} {r : ℕ}, Scale s.plan r → 400000000 ≤ s.plan.R →
  ∀ v : Visit, v.s = s → v.setup = 305 → s.process + Start.LiftSlot.elapsed v ≤ Rain.base s + 8000*s.Q

/-- Storage at the work-period boundary. Both actual values of the
crossing flag are allowed. It is used at a non-member's first Finish. -/
def Issued (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S) (y : (P.floor n).S) :=
  let w := portsAt P n arg
  ∃ (aux : ℕ) (advance crossing : Bool),
    coupled (P.lev n) w (P.cell n arg.center).2 (Caller.bank P n arg.center) ∧
    ∀ k < Live.Ribbon.count, (Caller.bank P n y).narrow k =
      (issueWith Live.Recover.Receiver.program (P.lev n) ⟨.guarded,305,aux⟩ w crossing advance).mail.narrow k

def IssuedGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    (n : ℕ) {i : Ten.Input (a.frame.floor n).S} {y : (a.frame.floor n).S},
    Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i y →
    (a.frame.cell n y).2.kind.live → Issued a.frame n i y

def RetainGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {q t : Time},
    PhysicalRead j.A x q t → (j.data x t).kind.live →
    ((j.data x q).kind ≠ .member ∧ Rain.base j.s + 8000*j.s.Q ≤ posAge j x q ∨
     (j.data x q).kind = .member ∧ posAge j x q < j.s.compute) →
    ∀ d, (Caller.bank a.frame j.n (j.h x t)).narrow (Slot.box Slot.util d) =
         (Caller.bank a.frame j.n (j.h x q)).narrow (Slot.box Slot.util d)

end
end Gacs.Paper.Frontier.Cradle.Glass


