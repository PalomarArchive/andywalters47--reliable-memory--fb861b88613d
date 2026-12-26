module

public import Lantern23.C
public import Sound23.Result

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet.FirstInk

theorem origin_lantern
    (clock : ∀ g (j : MachineStage g), j.startBirth → Twenty.Clock j.r j.h j.c j.M)
    (finish : ∀ g (j : MachineStage g) (init : j.startBirth), Harbor.installed j init) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.Born, Newborn.sourceAt j e := by
  intro g j init seen e
  have eq : (e.first init).read = decoded j.r j.h e.x e.v := e.hit.2.2.2.symm
  rcases origin_of_sound_rest clock finish (restore_lantern lantern_case) g j init seen (e.first init) with ⟨w,arm,stays⟩|germ
  · refine Or.inl ⟨w,?_,stays⟩
    obtain ⟨h1,h2,h3,h4,h5⟩ := arm
    exact ⟨h1,h2,h3,h4.trans (by rw [eq]),h5⟩
  exact Or.inr germ

end Gacs.Paper.Frontier.Cradle.Glass
