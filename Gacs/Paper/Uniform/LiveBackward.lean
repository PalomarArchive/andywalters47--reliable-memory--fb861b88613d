module

public import Gacs.Paper.Uniform.LiveCorridor

/-! I → §19.5. A one-directional transfer on the old
utility track. Start at the destination's middle read and
follow the actual left supplier at each intervening site.
The slot bound keeps the chosen source constant throughout. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Geometry
noncomputable section

variable {g : Geometry} {k : ℕ} {t : ℕ → ℕ}

structure Copies (g : Geometry) (k : ℕ) (t : ℕ → ℕ)
    (pins : ℕ → Pins) (sent : ℕ → Bool × Bool) : Prop extends Path g k t where
  set : ∀ i, i ≤ g.hops k →
    sent i = g.move (g.base+k-i) (t i) (pins i)
  track : ∀ i, i < g.hops k → (pins i).left = (sent (i+1)).1

variable {pins : ℕ → Pins} {sent : ℕ → Bool × Bool} (c : Copies g k t pins sent)
include c

theorem Copies.signal (i : ℕ) (h : i ≤ g.hops k) :
    (sent i).1 = g.tap k (pins (g.hops k)) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [c.set _ (le_refl _),source]
    simp only [move,relay,c.epoch _ (le_refl _),↓reduceIte]
  | of_succ i h ih =>
    rw [c.set i h.le]
    simp only [move,relay,c.epoch i h.le,ite_eq_right (g.earlier k h)]
    exact (c.track i h).trans ih

theorem Copies.received :
    (sent 0).2 = g.tap k (pins (g.hops k)) := by
  have a := c.signal 0 (Nat.zero_le _)
  rw [c.set 0 (Nat.zero_le _),Nat.sub_zero,c.atEnd] at a ⊢
  rw [g.capture c.right]
  exact a

end
end Gacs.Paper.Uniform.Live.Desk.Geometry

