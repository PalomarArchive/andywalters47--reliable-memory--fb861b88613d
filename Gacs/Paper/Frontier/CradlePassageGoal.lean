module

public import Gacs.Paper.Frontier.CradleFamily

/-! §19.13. Locate the entire ballot range on the physical writer strip. No lower clock rate or guessed launch date. -/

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

def Mark (r : Stage p δ) (o : ℤ) (t : Time) (d : Bool) (m : ℕ) : Prop :=
  ∀ i < r.s.Q, let y := pitch r o i
    Mature (atCell r.A ⟨y,t⟩) m ∧
    Twelve.colony y (atCell r.A ⟨y,t⟩).toHead = o ∧
    (atCell r.A ⟨y,t⟩).color = d

/-- The final contiguous interval with every pitch above the age
threshold, at the correct address, and with the same actual colour. -/
def Ramp (r : Stage p δ) (o : ℤ) (u : Time) (d : Bool) (k : ℕ) :=
  (k:Time) ≤ u ∧ ∀ t ∈ Set.Icc (k:Time) u, Mark r o t d (12000*r.s.Q)

def PivotGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o : ℤ} {a u : Time} {d : Bool},
    a+r.s.high < u → Voted r o a u d →
    ∃ k : ℕ, Ramp r o u d k ∧ ∀ n < k, ¬Ramp r o u d n

def RollbackGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o : ℤ} {a t : Time} {d : Bool},
    funded r.s → Survey r o a t → Mark r o t d (12000*r.s.Q) →
    ∀ w, a+267*r.s.high < w → w ≤ t →
    Mark r o w d (lossJ r.s) ∧ ∀ i < r.s.Q, ∀ k < r.s.Q,
      posAge r (pitch r o i) w ≤ posAge r (pitch r o k) w + 5*r.s.Q

structure Passage (r : Stage p δ) (o : ℤ) (v u : Time) (d : Bool) : Prop where
  inside : v < u
  floor : 2*r.s.high ≤ v
  low : ∀ i < r.s.Q, posAge r (pitch r o i) v < Rain.base r.s
  high : ∀ i < r.s.Q, Rain.base r.s + 8000*r.s.Q ≤ posAge r (pitch r o i) u
  live : ∀ t ∈ Set.Icc v u, Mark r o t d (lossJ r.s)

/-- All the writing ages are crossed in a single nonmember lifetime
on each lower pitch, irrespective of how much the clocks waited. -/
def PassageGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (R : Rise p δ) {o : ℤ} {a u : Time} {d : Bool},
    let r := lower R
    funded r.s → r.startBirth → inner R o → byStart R u →
    a+r.s.high < u → Voted r o a u d → ∃ v, Passage r o v u d

end
end Gacs.Paper.Frontier.Cradle.Splice

