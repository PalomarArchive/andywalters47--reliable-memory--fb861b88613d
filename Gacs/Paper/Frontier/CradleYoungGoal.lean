module

public import Gacs.Paper.Frontier.CradleDated
public import Gacs.Paper.Frontier.HueTint
public import Gacs.Paper.Frontier.IgnitionBoot
public import Gacs.Paper.Frontier.Deployed

/-! §21.12. Earliest possible physical sources of a first colour. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}
open SelfOrg Nineteen Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {k : ℕ}

/-- The speed bound allows extension and capture of younger germs.
It excludes membership, even after many stage boundaries. -/
def Young (d : Control.D s) (k : ℕ) :=
  d.kind.live → d.kind = .germ ∧ d.core.val.age.val ≤ k

def YoungGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {y : ℤ} {t : Time} {k : ℕ},
    r.startBirth → k+1 < r.s.U → cone r y k t →
    t < ((k+1:ℕ):Time)*r.s.low → r.present y t → Young (r.data y t) k

def BirthLagGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (R : Rise p δ) {o : ℤ} {b : Time},
    let r := lower R
    funded r.s → r.startBirth → inner R o → byStart R b →
    cohort r.r r.h o b → 1200*(r.s.Q:Time)*r.s.high < b

/-- Inspect any upper birth on the actual clean startup area.
Allow all phases. If no previous member is found, provide a voted
strip with explicit physical dates and an early left endpoint. -/
def SourceGoal : Prop :=
  ∀ (g : Goal) (R : Rise (Assembly.receiver.design g) g.val) {o : ℤ} {b : Time},
    let r := lower R
    funded r.s → r.startBirth → Stage.evaluated Assembly.receiver g r →
    inner R o → byStart R b →
    Ten.birth (level R).M.L (level R).h o b →
    cohort r.r r.h o b ∧ ∃ a u v t : Time,
      2*r.s.high ≤ a ∧ a+267*r.s.high < u ∧ u+oldLag r.s r.s.Q = t ∧
      v+2*r.s.high = t ∧ t+500*(r.s.Q:Time)*r.s.high = b ∧
      (a = 2*r.s.high ∨ a+5000000*(r.s.Q:Time)*r.s.high = u) ∧
      ((∃ y w, w ∈ Set.Icc v t ∧ belonging r.A o y w) ∨ ∃ d, Voted r o a u d)

end
end Gacs.Paper.Frontier.Cradle.Splice

