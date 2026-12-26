module

public import Gacs.Paper.Frontier.GlassRelay

/-! §§18–19.12 → §20.2. A genuine successor on the same lower run. In-flight mail at the observation stays in the tape. The next active input is established by the actual staggered calls. Liveness is required only of the old upper line used at this step. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height
variable {s : Level} {r : ℕ}


open Live.Access Live.Desk Live.Desk.Wave Live.Systematic
open RS

open Systematic.Clean
open Live.Desk.Wave.Drainage

variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {z : Higher (P.lev n)} {k : ℕ}

namespace AtPeriod
variable {ok : Scale P.plan r}
variable (step : AtPeriod P n v d z ok k)

    (room : Ribbon.Room (P.lev (n+1)) r) (setup : p.setup = 305)
    (codec : p.codec = Syntax.program) (cap : Slot.boxes ≤ mailCount (P.lev n))
    (fund : ∀ y : Wave.Triple (P.lev n), Funded v (task y))
    (alive : Clean.live d.paint (upperHistory v d.coins z k))
include step room setup codec cap fund alive

theorem next : AtPeriod P n v d z ok (k+1) := by
  have h := step.full room setup codec cap fund alive
  have cfg := step.opens.prepare h
  refine ⟨?_,cfg,?_⟩
  · intro x b
    rw [beforeNext,← shiftedWindow (P:=P) (n:=n) step.opens,
      ← upperAt (P:=P) (n:=n) (z:=z) step.opens b]
    exact coded h (step.inputs room setup codec cap fund alive b) step.opens.mode setup cap ok codec
  intro t e
  rcases lt_or_ge t (zeroAt (P.lev n).next k) with u|u
  · exact step.paid _ (by unfold Scheduled.untilAt;omega)
  exact step.opens.laterClock h u e
end AtPeriod

variable {g : Goal} {K : ℕ}

theorem runs (a : Assembly.Sized g K (Syntax.literal 305 128)) (n : ℕ)
    (z : Higher (a.frame.lev n)) (b : Bool) (coins : ℕ → ℤ → Bool)
    (spare : Extra (a.frame.lev n)) (k : ℕ)
    (viable : ∀ j < k, Clean.live b (upperHistory (Syntax.literal 305 128) coins z j)) :
    AtPeriod a.frame n (Syntax.literal 305 128)
      (enter (P:=a.frame) (n:=n) a.scale (Clean.expand z) b coins spare) z a.scale k := by
  let v := Syntax.literal 305 128
  induction k with
  | zero =>
    apply AtPeriod.first
    · exact started (P:=a.frame) (n:=n) v a.scale (Clean.expand z) b coins spare (a.funded n) rfl
    exact populated (P:=a.frame) (n:=n) v a.scale (Clean.expand z) b coins spare
  | succ k ih =>
    have cap : Slot.boxes ≤ mailCount (a.frame.lev n) :=
      Store.slots _ (show 129 ≤ a.layout.h from a.width.ge)
    exact (ih (fun j h => viable j (by omega))).next (a.headerWidth (n+1)) rfl rfl cap
      (a.funded n) (viable k (by omega))

end Ribbon
end
end Gacs.Paper.Frontier

