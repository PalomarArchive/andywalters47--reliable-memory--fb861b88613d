module

public import Gacs.Paper.Time19.LaterKeep

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

theorem printedBit (bank : ClockCopy) (clock : GClock) (g : Goal)
    (j : Stage (installed g) g.val) (e : j.Task) (lo hi : Time)
    (init : j.startBirth) (fresh : Fresh g e) (live : Occupied g e)
    (tr : Trail g e lo hi) :
    ∃ (i : ℕ) (k t y : Time), Later j e.x lo hi i k t y ∧
      ∃ z, Nineteen.close j.r.tracks.util (Nineteen.block j.s j.L j.h e.x e.v)
        (((installed g).wire j.n).store (SelfOrg.bitAt (installed g).orbit j.n e.x j.w t) z) := by
  obtain ⟨i,k,t,y,slot⟩ := hasReload g j _ _ _ _ tr.stretch
  have kept := holdLater g j _ _ _ _ _ _ _ _ tr.stretch slot
  have bit := broadcast g j _ _ _ _ _ tr.stretch kept
  refine ⟨i,k,t,y,slot,?_⟩
  rcases tr with ⟨rfl,clear,period⟩|⟨rfl,hit,post⟩
  · obtain ⟨entry,dry,correct,_⟩ := dryStrip g j e init fresh live clear
    obtain ⟨z,copy⟩ := noOverwrite g j e hi init live entry dry correct period
    rw [replay,bit] at copy
    exact ⟨z,copy⟩
  obtain ⟨z,copy⟩ := bank clock g j e hi init live hit post
  rw [bit] at copy
  exact ⟨z,copy⟩

end
end Gacs.Paper.Frontier.Time19
