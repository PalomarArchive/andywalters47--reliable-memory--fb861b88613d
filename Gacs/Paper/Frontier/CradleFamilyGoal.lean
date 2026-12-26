module

public import Gacs.Paper.Frontier.CradleBoundary

/-! §21.12. Follow a physical colour to its first appearance as a member of this body, even if no earlier body was ever decoded. -/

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
open Nineteen

def Owned (r : Stage p δ) (o x : ℤ) (b : Time) (d : Bool) :=
  belonging r.A o x b ∧ (atCell r.A ⟨x,b⟩).color = d

def First (r : Stage p δ) (o x : ℤ) (b : Time) (d : Bool) :=
  Owned r o x b d ∧ ∀ y t, t < b → ¬Owned r o y t d

def FirstGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o x : ℤ} {b : Time} {d : Bool},
    Owned r o x b d → ∃ y t, t ≤ b ∧ First r o y t d

/-- A member of the first such colour cannot be funded by a grant,
since that grant spends a real earlier donor of the same colour. -/
def AncestorGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o x : ℤ} {v t b : Time} {d : Bool},
    funded r.s → Survey r o v b → First r o x b d →
    v+r.s.high < t → t < b → b+r.s.high ≤ t+512*r.s.Q*r.s.high →
    Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o ∧
    Mature (atCell r.A ⟨x,t⟩) (768*r.s.Q) ∧ (atCell r.A ⟨x,t⟩).color = d

/-- A real cohort seen at an upper birth. Even if physical predecessors
were never visible, the very same colour has a fresh voted source. -/
def FamilyGoal : Prop :=
  ∀ (g : Goal) (R : Rise (Assembly.receiver.design g) g.val) {o : ℤ} {b : Time},
    let r := lower R
    funded r.s → r.startBirth → Stage.evaluated Assembly.receiver g r →
    inner R o → byStart R b → Ten.birth (level R).M.L (level R).h o b →
    ∀ i < r.s.Q, let d := (atCell r.A ⟨pitch r o i,b⟩).color
    ∃ y z a u, z ≤ b ∧ First r o y z d ∧ u < z ∧ 2*r.s.high ≤ a ∧
      a+267*r.s.high < u ∧ (a = 2*r.s.high ∨ a+5000000*r.s.Q*r.s.high = u) ∧
      Voted r o a u d

end
end Gacs.Paper.Frontier.Cradle.Splice

