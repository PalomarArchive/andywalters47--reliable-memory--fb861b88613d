module

public import Gacs.Paper.Time19.AtOpen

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

open WorkBand.Cycle WorkBand.Loading

def SameTick (g : Goal) {j : Stage (installed g) g.val} (e : j.Task) (h : Time) :=
  (atMachine (Ribbon.receiver305 g) j e.x (afterStorm e) h).center.2.1.tick =
    (decoded j.r j.h e.x e.u).2.1.tick

def Reprint (g : Goal) {j : Stage (installed g) g.val} (e : j.Task) (h : Time) :=
  ∃ z, Nineteen.close j.r.tracks.util (Nineteen.block j.s j.L j.h e.x e.v)
    (((installed g).wire j.n).store
      (Finish.toss (Ribbon.receiver305 g) j e.x (afterStorm e) h) z)

end
end Gacs.Paper.Frontier.Time19
