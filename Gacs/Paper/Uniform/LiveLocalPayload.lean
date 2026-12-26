module

public import Gacs.Paper.Uniform.LiveLocalCalendar

/-! §§18.5,19.11. The first complete packet actually
unloaded by the common clean program, in both branches.
The source is the time-zero physical memory. The observation
is at each receiving column's own end of the three copies.
No decoding, repair or claim about subsequent gates follows. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}



def initialPacket (v : Literal p m) (d : Seed s) (x : ℤ) :=
  Fabric.gather s.next fun j =>
    d.array v (x+sourceColumn s.next 0 j.val) 0 (payloadAt (unitAt j.val))


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

theorem oldStack (a : inside s.next i) (k : Piece s) :
    word v d x i (beginAt y) (.stack s.next.P) k.val = d.array v (x+i) 0 (payloadAt k) := by
  have sequence := priorJobs reads.cost
  suffices ∀ t ≤ firstAge s.next (updateMode y),
      word v d x i (s.next.process+t) (.stack s.next.P) k.val = d.array v (x+i) 0 (payloadAt k)
    from this _ le_rfl
  intro t e
  induction t with
  | zero => exact initialWord h reads md a k
  | succ t ih =>
    have now := sequence.era (show t ≤ firstAge s.next (updateMode y) by omega)
    have task := sequence.2.2 t e
    have g : Allocated s (.stack s.next.P) := rfl
    have z : k.val < (Place.stack s.next.P).w := k.isLt
    rw [← Nat.add_assoc]
    refine Eq.trans ?_ (ih (by omega))
    cases w : prior s.next (updateMode y) t with
    | none =>
      exact fixedIdle h reads md dry room a now (by rw [task _ a,w]) g z
    | some l =>
      obtain ⟨u,q,p⟩ := priorDestination _ w
      have r : Day v y (s.next.process+t) l :=
        ⟨now,by rw [Nat.add_assoc];exact sequence.era e,by rw [← w];exact task⟩
      exact fixedCopy h reads md dry room a r g z (by rw [p];exact q) (by rw [p];simp)

theorem beginPacket : packed v d x (beginAt y) 0 = initialPacket v d x := by
  apply congrArg (Fabric.gather s.next)
  funext j
  have w := (ready (firstFits s.next (updateMode y)) 0 false).left
  have a : inside s.next (sourceColumn s.next 0 j.val) :=
    ⟨by omega,Int.ofNat_lt.mpr ((w.bounds (d₀:=j.val) j.isLt).2.trans_le w.fits)⟩
  have e := oldStack h reads md dry room a (unitAt j.val)
  unfold word oldWord at e
  rw [part_piece] at e
  exact e

theorem firstPayload :
    let b := updateMode y
    spreadWord v d x (beginAt y+60*s.next.Q) (firstTarget b)
      (firstSlot s.next b) room (firstFits s.next b).upper = initialPacket v d x :=
  (unloadPacket h reads md dry room (firstFits s.next _) (firstJobs reads.cost)).trans
    (beginPacket h reads md dry room)

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

