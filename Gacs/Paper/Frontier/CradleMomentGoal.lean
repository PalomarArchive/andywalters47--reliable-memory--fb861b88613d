module

public import Gacs.Paper.Frontier.CradlePassage
public import Gacs.Paper.S17.ClockRead

/-! §§10.16, 13.3 and 19.13. Real calls at each intervening ballot age. Each is sampled on the actual history before installation. -/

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

open Uniform.Live
variable {d : Bool}

structure Studio (r : Stage p δ) (o : ℤ) (a b : Time) (d : Bool) : Prop
    extends Passage r o a b d where
  clear : ∀ i < r.s.Q, ∀ t ∈ Set.Icc a b, viewed r.A (pitch r o i) t

structure Write (r : Stage p δ) (x : ℤ) (v t : Time) (k : ℕ) : Prop where
  fired : switch r.h x t
  paid : PhysicalRead r.A x v t
  age : posAge r x v = k
  next : posAge r x t = k + 1

def GatherGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (R : Rise p δ) {o : ℤ} {a u : Time} {d : Bool},
    let r := lower R
    funded r.s → r.startBirth → inner R o → byStart R u →
    a+r.s.high < u → Voted r o a u d → ∃ v, Studio r o v u d

def ReadGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o : ℤ} {d : Bool} {a b : Time} {i : ℕ},
    Studio r o a b d → i < r.s.Q → ∀ t ∈ Set.Ioc a b,
    let x := pitch r o i
    switch r.h x t →
    ∃ v, PhysicalRead r.A x v t ∧ posAge r x v ≤ posAge r x t ∧
      posAge r x t ≤ posAge r x v + 1 ∧ (Rain.base r.s ≤ posAge r x v → a < v)

def MomentGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o : ℤ} {d : Bool} {a b : Time} {i k : ℕ},
    Studio r o a b d → i < r.s.Q →
    Rain.base r.s ≤ k → k < Rain.base r.s + 8000*r.s.Q →
    ∃ v t, a < v ∧ t ≤ b ∧ Write r (pitch r o i) v t k ∧
      ∀ u ∈ Set.Ico a t, posAge r (pitch r o i) u ≤ k

end
end Gacs.Paper.Frontier.Cradle.Splice

