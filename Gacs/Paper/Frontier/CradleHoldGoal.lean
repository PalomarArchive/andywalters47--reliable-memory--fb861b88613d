module

public import Gacs.Paper.Frontier.CradleSource
public import Gacs.Paper.Frontier.TraverseBehind

/-! §21.12. Lower colour boundary at the beginning of a race, and earlier upper occupancy before an apparent birth. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

/-- A silence test covers both actual ports including unaligned
senders. It says nothing about the Creating bit. -/
def Still (r : Stage p δ) (x : ℤ) (t : Time) :=
  (∀ u ≤ t, Fourteen.guard r.M r.h x u true) ∧
  ∀ y, |y-x| ≤ 2*(r.M.B:ℤ) → ∀ u ≤ t, r.present y u → FirstHue.Quiet (r.data y u) 3000

def HoldGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {x : ℤ} {t q : Time},
    2*SelfOrg.cost ≤ p.plan.R → Still r x t → q ≤ t → r.present x q →
    r.present x t ∧ r.hue (r.h x t) = r.hue (r.h x q)

/-- A fresh birth on the upper layer has no earlier observed
occupation at that base. An isolated one has no nearby earlier
observation either, including times outside its local test. -/
def ClearGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (R : Rise p δ) {o : ℤ} {b : Time},
    let r := level R
    2*SelfOrg.cost ≤ p.plan.R → r.startBirth → inner R o → byStart R b →
    Ten.birth r.M.L r.h o b →
    (∀ q < b, ¬r.present o q) ∧
    (Ten.isolatedBefore r.M.L r.M.B r.h o b →
      ∀ q < b, ∀ y, |y-o| < 3*(r.M.B:ℤ) → ¬r.present y q)

/-- The strip of cells outside the one initial hole has the message
colour throughout the startup prefix, at every occupied time.
Inside the hole all live records at this date are also young centres. -/
def BoundaryGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {x : ℤ},
    Lift21.LocalInput r.trial p.orbit r.n x r.w →
    2*SelfOrg.cost ≤ p.plan.R → r.startBirth →
    ∃ l h : ℤ, l ≤ h ∧ h-l ≤ 7*Lift21.span p.plan r.n ∧ 3*(h-l) < Lift21.big p.plan r.n ∧
    ∀ y, |y-x| ≤ 300*Lift21.big p.plan r.n →
    ∀ v : Time, v ≤ start p.plan r.n → r.present y v →
      FirstHue.Quiet (r.data y v) 3000 ∧
      ((y+(r.M.B:ℤ) ≤ l ∨ h ≤ y) → r.hue (r.h y v) = r.trial.msg 0)

end
end Gacs.Paper.Frontier.Cradle.Splice

