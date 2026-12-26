module

public import Gacs.Paper.Frontier.CurtainRun
public import Gacs.Paper.Frontier.CallerPosting

/-! §19.7. Both rails of a finished deterministic bank and of the
random bank persist until Process on every unmasked member column.
The endpoint ages are observed. There is no assumed monotonicity. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}

open Loading.Post Live.Caller.Ballots
variable {g : Goal} {K : ℕ} (A : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {ε : ℝ} (J : Stage A.design ε)

def BallotGoal : Prop :=
  ∀ {g : Goal} {K : ℕ} (A : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {ε : ℝ} (J : Stage A.design ε) {e : J.RecoveryWindow} {a t k u v},
    carries e k a t → members J.r J.h e.y a → k < J.s.Q →
    J.pinTime a Twelve.reach ≤ u → u ≤ v → v < t →
    ∀ ell : Option (Fin 3), Live.Caller.Ballots.starts J.s ell + Visit.code ⟨J.s,0,305⟩ ≤ heightAt J e.y k u →
    heightAt J e.y k v < J.s.process → ∀ b,
      Caller.Field.pin A J (Slot.box (Live.Caller.Ballots.target ell) b) (J.h (point J e.y k) v) =
        Caller.Field.pin A J (Slot.box (target ell) b) (J.h (point J e.y k) u)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

