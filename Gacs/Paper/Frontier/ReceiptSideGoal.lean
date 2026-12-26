module

public import Gacs.Paper.Frontier.WorkIsland

/-! §§18–20.7. In the 4.2 bodies around the task it
has at least one clean exterior. On a direct strike every hit in
even the padded window lies in its wake in the sense below.
No assumption of a common receipt date or of mail delivery. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Gated
open Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Task)

def core (y : ℤ) : Prop :=
  10*e.x-16*(j.s.next.B:ℤ) ≤ 10*y ∧ 10*y < 10*e.x+26*(j.s.next.B:ℤ)

def injury (y : ℤ) (t : Time) : Prop :=
  core e y ∧ Ten.active j.s.next.high e.a t ∧ j.h y t ∈ j.L.L.bad

def cleanSide (d : Bool) : Prop :=
  ∀ y t, injury e y t → if d then y < e.x else e.x+(j.s.next.B:ℤ) ≤ y

def Thin : Prop :=
  ∀ y t z u, injury e y t → injury e z u →
    |y-z| < 12*(j.s.B:ℤ) ∧ Twenty.narrow j.s t u

def Near : Prop :=
  ∀ y t, hitAt j.s j.L j.h e.x e.a false y t →
    ∀ z u, hitAt j.s j.L j.h e.x e.a true z u →
      |y-z| < 12*(j.s.B:ℤ) ∧ Twenty.narrow j.s t u

def ExposureGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Task),
    Twenty.guarded j.r j.h e.x e.a true →
    Thin e ∧ (e.clearWork → ∃ d, cleanSide e d) ∧ Near e
end
end Gacs.Paper.Frontier.Gated
