module

public import Gacs.Paper.Uniform.LiveFenceStore
public import Gacs.Paper.Uniform.LiveMailSink

/-! §§18.1–4. The actual planned sender and receiver words, including
a prior wave, satisfy the checked address format at every pitch. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
variable {s : Level} {i : ℤ}

theorem markKey (b : within s i) (k l : Bool) (g : Data) :
    indexed s (mark s k l g i) := by
  obtain ⟨_,_⟩ := onto s k b
  exact ⟨rfl,show (place s k i).toNat < s.Q by omega⟩

theorem streamKey (s : Level) (k : Bool) (g : Data) (t : ℕ) (j : ℤ) :
    keyed s (stream s k g t j) := by
  intro z eq
  rw [stream] at eq
  split at eq
  · rename_i h
    cases eq
    exact markKey ⟨h.1,h.2.2⟩ _ _ _
  contradiction

theorem landedKey (b : within s i) (k : Bool) (old : Option Data) (g : Data) (t : ℕ) :
    keyed s (landed s k old g t i) := by
  intro z eq
  rw [landed] at eq
  split at eq
  · obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact markKey b _ _ _
  split at eq
  · contradiction
  cases eq
  apply markKey
  unfold within index rank
  unfold within at b
  omega

end Gacs.Paper.Uniform.Live.Mail

