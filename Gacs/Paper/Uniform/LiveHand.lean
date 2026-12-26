module

public import Gacs.Paper.Uniform.LiveReceive

/-! §19.5. The corresponding source is at the ordinal
inside the selected argument, never at a synthetic read
port. It is actually sampled inside the stated data window. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  (w : Trace v z) (r : Fin 3) {i : ℤ} {k : ℕ}
  (a : inside z.bottom i) (b : Funded v z) (u : Inputs w r)

include a u in
theorem reads (g : Geometry) (d : g.duration ≤ z.bottom.Q)
    (size : g.word = z.q) (e : i.toNat = g.base+k) (h : k < 3*g.word) :
    decoded z (k%z.q) (pins (line w r i g k (g.hops k)).blur) := by
  have s : i-(g.hops k:ℤ) = ((k%z.q:ℕ):ℤ) := by
    have l := g.source k
    have q := (back a e _ (le_refl (g.hops k))).1
    rw [size] at l
    unfold inside at a
    omega
  have t := channel z.bottom i r g k h d (g.hops k) (le_refl _)
  have pos : 0 < z.q := by rw [←size]; omega
  unfold line
  rw [s] at t ⊢
  exact u _ ⟨k%z.q,Nat.mod_lt k pos⟩ t.1.le t.2

include a b u in
def copyAt (e : i.toNat = (layout (machine v) z).base+k)
    (h : k < 3*(layout (machine v) z).word) : Delivery v z k where
  sample := line w r i (layout (machine v) z) k
  path := route w r a e h b.post b
  address j y := (upstream w r a e h b.post b j y).2.1
  present j y := (upstream w r a e h b.post b j y).1
  previous j y := follows w r a e h b.post b j y
  source := reads w r a u _ b.post rfl e h

include a b in
theorem later {g : Geometry} (h : k < 3*g.word) (d : g.duration ≤ z.bottom.Q)
    {t : ℕ} (l : stamp z.bottom i r g k < t) (e : t < loadAt z.bottom i r) :
    g.middle k < elapsed (w.row t i) := by
  have f := trail z.bottom i r g k a b.quarter.1 h d 0 (Nat.zero_le _)
  simp only [moment,Nat.sub_zero,Nat.cast_zero,sub_zero] at f
  have q := load_succ z.bottom i r
  have j := (ordered _ _ r a b.quarter.1).2.2
  unfold elapsed
  rw [(w.early_tick b r a _ (f.2.2.trans l.le) (by omega)).2,w.level _ _ a]
  unfold stamp date at l
  unfold offset count
  omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave

