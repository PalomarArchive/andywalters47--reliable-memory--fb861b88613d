module

public import Gacs.Paper.Uniform.LiveSelf
public import Gacs.Paper.Uniform.LiveCrossing

/-! §19.5. At the exact old reads of the wave, only the
three decoded narrow lanes and two adjacent pins are
external inputs to the argument-copy proof. They are
asked for in the last two Q ages of preparation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  (w : Trace v z) (r : Fin 3)

def Inputs := ∀ t (a : Fin z.q),
  base z.bottom r ≤ count z.bottom a.val t →
  count z.bottom a.val t < base z.bottom r + z.bottom.Q →
  decoded z a.val (pins (w.row t a.val).blur)

variable {g : Geometry} {k : ℕ} {i : ℤ}
  (a : inside z.bottom i) (e : i.toNat = g.base+k)
  (h : k < 3*g.word) (d : g.duration ≤ z.bottom.Q) (b : Funded v z)

def line (i : ℤ) (g : Geometry) (k j : ℕ) :=
  w.row (moment z.bottom i r g k j) (i-j)

include a e
theorem back (j : ℕ) (y : j ≤ g.hops k) : inside z.bottom (i-j) := by
  unfold inside at *
  unfold Geometry.hops at y
  omega

include h d b
theorem upstream (j : ℕ) (y : j ≤ g.hops k) :
    Seen v z (line w r i g k j) ∧
    Boot.ordinal (line w r i g k j) = g.base+k-j ∧
    elapsed (line w r i g k j) =
      count z.bottom (i-j) (moment z.bottom i r g k j) - base z.bottom r := by
  have l := back a e j y
  have s := trail z.bottom i r g k a b.quarter.1 h d j y
  have u := s.2.1.trans (prior _ _ r a b.quarter.1)
  have f := (ordered _ _ r a b.quarter.1).2.2
  have n := load_succ z.bottom i r
  have q := (w.early_tick b r l _ s.2.2 (by omega)).2
  refine ⟨w.seen u l b s.1,?_,?_⟩
  · unfold line
    rw [w.ordinal u l]
    unfold inside at a
    omega
  unfold elapsed line
  rw [q,w.level _ _ l,index]

theorem route :
    Geometry.Path g k (fun j => elapsed (line w r i g k j)) := by
  refine ⟨h,?_,?_⟩
  · rw [(upstream w r a e h d b 0 (Nat.zero_le _)).2.2]
    simp only [Nat.cast_zero,sub_zero,Nat.sub_zero,moment,stamp_age,Nat.add_sub_cancel_left]
  intro j u
  rw [(upstream w r a e h d b j u.le).2.2,(upstream w r a e h d b (j+1) u).2.2]
  have f : moment z.bottom i r g k (j+1) = moment z.bottom i r g k j - 1 := by
    unfold moment; omega
  rw [f]
  have n : i-(j:ℤ)-1 ≤ i-((j+1:ℕ):ℤ) ∧ i-((j+1:ℕ):ℤ) ≤ i-(j:ℤ)+1 := by omega
  have t := next_read z.bottom (i-j) (t := moment z.bottom i r g k j) n
  omega

theorem follows (j : ℕ) (y : j < g.hops k) :
    Table.data .left (line w r i g k j).blur =
      field (machine v) (line w r i g k (j+1)) := by
  have u := (trail z.bottom i r g k a b.quarter.1 h d j y.le).2.1.trans
    (prior _ _ r a b.quarter.1)
  have n := (trail z.bottom i r g k a b.quarter.1 h d (j+1) y).2.1.trans
    (prior _ _ r a b.quarter.1)
  have l := back a e j y.le
  have k₁ := back a e (j+1) y
  unfold line
  rw [(w.sides _ u _ l).1,← w.fieldAt n k₁]
  congr 2
  · have q := (trail z.bottom i r g k a b.quarter.1 h d j y.le).1
    unfold moment at *
    omega
  omega

end
end Gacs.Paper.Uniform.Live.Desk.Wave

