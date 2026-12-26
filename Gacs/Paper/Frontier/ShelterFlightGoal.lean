module

public import Gacs.Paper.Frontier.ShelterRepeat
public import Gacs.Paper.Frontier.ShelterRunGoal

/-! §§19.5,20.2. A complete physical launch with a guarded read band,
indexed just by the pitch and dates. The same records are used whether
or not the two captures form a switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.Task)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

structure Flight (j : Stage D δ) (x : ℤ) (wall start last : Time) (r : Fin 3) where
  i : ℕ
  core : Core j.s i
  a : Time
  b : Time
  within : start ≤ a ∧ a < b ∧ b ≤ last
  early : heightAt j x i a = beginRound j.s r
  late : heightAt j x i b = endRound j.s r
  run : Pass j x a b i r (j.RimStrip x a b i)
  ends : run.cut = run.stop
  dry : ∀ w, smudge j.s j.L j.h x wall w → w ≤ b+3*j.s.high →
      w+60000000*j.s.high < a


def Launched (q : j.RecoveryWindow) :=
  ∃ skip : Fin 3, ∀ r, r ≠ skip → Nonempty (Flight j q.y q.a q.u q.v r)

def FlightGoal : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} (q : j.RecoveryWindow),
    400000000 ≤ j.s.plan.R → Covers q → Launched q

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

