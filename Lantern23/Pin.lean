module

public import Sound23.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle.Shelter.Duet.FirstInk Soundings

def LanternCase : Prop :=
  ∀ g (j : MachineStage g) (init : j.startBirth) (e : j.New)
    (r : Row j e) (p : Slot r init), Basin.Hot r → ¬Mismatch r p

theorem restore_lantern (paid : LanternCase) : SoundRest := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ row
  obtain ⟨r,_,hot,_,p,bad⟩ := row
  exact (paid g j init e r p hot bad).elim

end Gacs.Paper.Frontier.Cradle.Glass
