module

public import Gacs.Paper.S17.DryDuration
public import Gacs.Paper.Frontier.Foundation
public import Gacs.Paper.S17.ReserveIncident
public import Gacs.Paper.Gap15.ClockRecoveryFinal
public import Gacs.Paper.Frontier.ScarResponse
public import Gacs.Paper.Frontier.WorkRecovery
public import Gacs.Paper.Frontier.Processor
public import Gacs.Paper.Frontier.Restore
public import Gacs.Paper.Frontier.Prelude
public import Gacs.Paper.S17.ClockCandidate
public import Gacs.Paper.Frontier.ColorRoute
public import Gacs.Paper.Frontier.Protected
public import Gacs.Paper.Gap15.Handover

/-! The physical interpreter and margins depend only on the installation. They precede the proof of the narrowed clock obligations. -/

@[expose] public section

namespace Gacs.Paper.Installation
open Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable (f : Gacs.Paper.Installation) (g : Goal)
open Fifteen

def frame (n : ℕ) :=
  Uniform.Fabric.staged (Uniform.Live.Desk.machine (f.instructions g)) (f.design g).coefficient (f.design g) n
    ((f.design g).affordable n) (f.resources g) (f.funds g)

def hardware := (f.design g).assemble (f.frame g)
  (fun n => (f.design g).slot n (f.stores g n) (f.random g n))
  (f.design g).tint

theorem uniformAt : Twenty.Uniform (f.design g).qread (f.hardware g) :=
  fun n => Uniform.Fabric.run (Uniform.Live.Desk.machine (f.instructions g)) (f.design g).coefficient (f.design g) n
    ((f.design g).affordable n) (f.resources g) (f.funds g) (f.fixed g) ((f.design g).directory n)

theorem margins : Lift21.Margins g.val (f.design g).base.plan :=
  ⟨⟨f.resources g,f.large g⟩,f.enough g,f.room g⟩

end
end Gacs.Paper.Installation
