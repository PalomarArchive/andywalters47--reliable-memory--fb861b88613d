module

public import Gacs.Paper.S17.RidgeDepth
public import Gacs.Paper.S17.ShoulderFlag
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Measured mark budget for a landing just before a strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- By two upper periods of continuous support, the timer is fully
reset or the last active service read saw a strictly higher port. If
the flag remains, that read saw a strictly higher port. -/
theorem full_mark (g : k < j.s.Q) (clear : ¬e.scar k) :
    let y := Nineteen.place j.s e.y k
    (j.fields.delay (j.h y b) = loaded markDelay ∨
      ∃ w, a ≤ w ∧ w < b ∧ b < w+2*j.s.high ∧ ¬anyExposed (Control.read (j.readControl y w)) ∧
        Fourteen.higher (Control.read (j.readControl y w))) ∧
    ((j.fields.repair (j.h y b)).decaying = true →
      ∃ w, a ≤ w ∧ w < b ∧ b < w+2*j.s.high ∧ ¬anyExposed (Control.read (j.readControl y w)) ∧
        Fourteen.higher (Control.read (j.readControl y w))) := by
  let y := Nineteen.place j.s e.y k
  have room := q.land.near.le
  have r := q.live g clear
  obtain ⟨w,e,d,z,auth⟩ := r.latest room
  have call := j.physical (atTime j.h w) y _ auth
  have p₀ := call.service (r.active ⟨e,d.le⟩) (r.active ⟨r.first,le_rfl⟩)
  have out := congrArg (fun u => (u.2.1,u.2.2.1)) p₀
  change (repairControl (Control.read (j.readControl y w)) (j.fields.delay (j.h y w))).2 =
    ((j.fields.repair (j.h y b)).decaying,j.fields.delay (j.h y b)) at out
  have quiet : ¬anyExposed (Control.read (j.readControl y w)) := by
    rintro ⟨dir,_,unpaired,raw⟩
    have date : w ∈ Set.Icc a b := ⟨e,d.le⟩
    have links := j.whole_readOn g (q.land.base _ date).1 (r.tests w date)
    rcases links.2 dir with edge|seen
    · exact raw (.inl ⟨r.live w date,edge⟩)
    exact unpaired seen.1
  by_cases hi : Fourteen.higher (Control.read (j.readControl y w))
  · exact ⟨.inr ⟨w,e,d,z,quiet,hi⟩,fun _ => ⟨w,e,d,z,quiet,hi⟩⟩
  rw [clear_mark _ _ quiet hi] at out
  exact ⟨.inl (congrArg Prod.snd out).symm,fun hp => False.elim
    (Bool.noConfusion ((congrArg Prod.fst out).trans hp))⟩


end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
