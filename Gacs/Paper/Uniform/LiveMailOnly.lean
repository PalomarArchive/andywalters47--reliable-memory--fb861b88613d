module

public import Gacs.Paper.Uniform.LiveMailPassage
public import Gacs.Paper.Uniform.LiveMailSeed
public import Gacs.Paper.Uniform.LiveProgram
public import Gacs.Paper.Uniform.LiveOutside

/-! §18.1. The visible old view of one call on a tiled row. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

def Seed.oldInput (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (i : ℤ) :=
  looks (Access.input (d.site v x t i).blur)

theorem Seed.shown (v : Literal p m) (d : Seed s) (x i : ℤ)
    (e : t ≤ 132*s.next.process) (j : Bool) :
    Access.sees (d.site v x t i).blur j = true := by
  change ((d.port v x t i).side j).here.live = true
  rw [Seed.portSide e]
  change decide ((d.site v x t (i+sign j)).data.center.2.1.kind.live) = true
  rw [Seed.member (d.initialClock v e)]
  decide


end
end Gacs.Paper.Uniform.Live.Desk.Wave

