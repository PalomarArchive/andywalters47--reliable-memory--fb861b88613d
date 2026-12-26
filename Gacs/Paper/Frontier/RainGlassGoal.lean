module

public import Gacs.Paper.Frontier.RainCall
public import Gacs.Paper.Frontier.CallerAperture

/-! §14.8 and §19.13. The actual letter at a surviving call sees the physical narrow tape and the old colour on every level, including on a germ or growth arm. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}

def WindowGoal : Prop :=
  ∀ (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S) (d : Bool),
    (P.cell n (arg.side d)).2.kind.live →
    seen ((portsAt P n arg).side d) (bank P n (arg.side d))

def ColorGoal : Prop :=
  ∀ (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S),
    (P.cell n arg.center).2.kind.live →
    (portsAt P n arg).center.color = printTone (P.cell n arg.center).2

def FillGoal : Prop :=
  ∀ (P : Tower) (n : ℕ) (y : (P.floor n).S), ∀ k, Live.Ribbon.count ≤ k →
    (bank P n y).narrow k = false

def ClipGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {x : ℤ} {q t : Time},
    PhysicalRead j.A x q t → (j.data x q).kind.live → (j.data x t).kind.live →
    (j.data x q).core.val.age.val ≠ j.s.U-1 →
    let y := portsAt a.frame j.n (readAt a j x q)
    y.center.head = face (j.data x q) y.center.old.fresh ∧
    y.center.color = printTone (j.data x q) ∧
    y.center.old = bank a.frame j.n (j.h x q) ∧
    ∃ (aux : ℕ) (adv : Bool), (bank a.frame j.n (j.h x t)).narrow =
      (issueWith Emergence.program j.s ⟨.guarded,305,aux⟩ y false adv).mail.narrow

end
end Gacs.Paper.Frontier.Cradle.Glass

