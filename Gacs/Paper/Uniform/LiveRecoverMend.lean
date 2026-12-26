module

public import Gacs.Paper.Uniform.LiveRecoverSelect

/-! §19.5. Corrected data already at 96, no initialization of the certificate or output registers. The validator and rewrite are charged inside the same decoder slot. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

open Frontier
variable {q : Level} {d : Point.Addr} {blank latent w : Line}

def finalize (q : Level) (H : ℕ) (d : Point.Addr) (blank latent : Line) :=
  thenJob (price H) (stage q H) (Point.sweep d (Binary.width q) blank latent)

def bill (H : ℕ) := price H + 16

theorem affording (h : 0 < H) : bill H ≤ 1000000*H^2 :=
  (Nat.add_le_add_left (by decide : 16 ≤ 50) (price H)).trans (cost h)

theorem delivered (p : Plays H x t (bill H) (finalize q H d blank latent))
    (read : ∀ i < H, x t i rawSlot = w i) (room : Binary.width q ≤ H) (e : i < H) :
    x (t + bill H) i d.val = Point.mix (decide (i < Binary.width q)) (blank i) (latent i)
      (Gate.apply w (valid q)) (Gate.apply w vacant) (!(w (H-1))) (w i) := by
  obtain ⟨first,last⟩ := split_run p
  obtain ⟨⟨yes,vacantFlag,rand⟩,raw⟩ := certify first room e
  have held0 : ∀ i < H, held x t i = w i := read
  rw [Gate.nearby (Gate.longer (validFits q) room) held0] at yes
  rw [Gate.nearby (Gate.longer (vacantFits q) room) held0] at vacantFlag
  rw [held0 _ (by omega)] at rand
  change x (t+price H+16) i d.val = _
  rw [Point.writtenOut last e,yes,vacantFlag,rand]
  exact congrArg (Point.mix _ _ _ _ _ _) (raw.trans (read i e))

end Gacs.Paper.Uniform.Live.Recover.Test

