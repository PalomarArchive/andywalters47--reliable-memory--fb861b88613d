module

public import Sound23.Pin
public import Sound23.Exit

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Soundings

/-- A long hot launch leads to a source or a real mismatched read on that sender. -/
theorem sound_case : SoundCase := by
  intro g j init clock finish e r long which
  by_cases done : Newborn.originAt j e
  · exact .inl done
  by_cases bad : ∃ p : Slot r init, Mismatch r p
  · exact .inr bad
  have recent : recentRead r := by
    by_contra no
    obtain ⟨p,b,w₀,M,a,launch⟩ := landing clock finish (which.resolve_right no) no done
      (fun p miss => bad ⟨p,miss⟩)
    exact no (Thrust.sound_read launch long)
  exact paid_landfall clock finish recent

end Gacs.Paper.Frontier.Cradle.Glass
