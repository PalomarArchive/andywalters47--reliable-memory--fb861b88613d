module

public import Gacs.Paper.Frontier.RainGlassLastGoal

/-! Recover the needed alignment from the same five-age bound already paid by Purge. -/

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
/-- Every interval used here is a 268-dwell suffix of the actual studio.
The §21 origin guard pays for this using Splice.sight. -/
def Checkpoints {ds : Design} (j : Stage ds δ) (o : ℤ) (u v₀ : Time) :=
  ∀ w t, u ≤ w → w+268*j.s.high = t → t ≤ v₀ → Survey j o w t

def LongGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → ∀ i < j.s.Q, ∀ t ∈ Set.Icc u v₀,
    Rain.base j.s + 512*j.s.Q ≤ tickAt j (pitch j o i) t → u+268*j.s.high ≤ t

def PairGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → funded j.s → Checkpoints j o u v₀ →
    ∀ i, i+1 < j.s.Q → ∀ t, u+268*j.s.high ≤ t → t ≤ v₀ →
    let l := tickAt j (pitch j o i) t
    let h := tickAt j (pitch j o (i+1)) t
    (Rain.base j.s + 5 ≤ l ∨ Rain.base j.s + 5 ≤ h) →
    l ≤ h+1 ∧ h ≤ l+1

def TwoGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Studio j o u v₀ b → funded j.s → Checkpoints j o u v₀ → Two (a:=a) j o u v₀

end
end Gacs.Paper.Frontier.Cradle.Glass

