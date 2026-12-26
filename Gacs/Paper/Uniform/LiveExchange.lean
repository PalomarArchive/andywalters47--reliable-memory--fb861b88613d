module

public import Gacs.Paper.Uniform.LiveDirect

/-! I → F. Literal packet post, read-back, restore,
and votes. The read-back observes a simultaneous post at
its own offset before the old drawer is consulted. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Calendar
open Template Access Instruction
open Schedule (branch)
open scoped Classical
noncomputable section

variable {m : ℕ} {r a : Sample → ℕ} (p : Plan)

def stage (age : Form m 70 a) :
    Schedule m 104 (fun x => (visit p x).stage (signal x) (a x)) := by
  let pair := decoded m false
  let pre := Schedule.copy <| Flight.spreading (pair.piece.widen (e := 70))
    (Form.const Slot.refresh) (Form.const 0) age false
  let work := Schedule.payload p true (TapeName.fixed (whole Slot.refresh))
    (TapeName.fixed (whole postSlot)) (age.sub (Q m 60).widen)
  let act := branch 100 (age.lt (Q m 60).widen) pre work
  exact (branch 102 (Flag.yes pair.present) act Schedule.stop).rename (by
    intro x
    simp only [pairs,entry,coords,Visit.stage,Bool.false_eq_true,↓reduceIte]
    rcases (signal x).toMail with _|⟨i,j⟩ <;> rfl)

theorem back (v : Visit) {k w : ℕ} (c : Twenty.Command v.s k w) (r age : ℕ)
    (f : ℕ → Bool) (hr : ∀ j, (c.offer j).isSome = f j.val) :
    (if (coords c.fromMail).isSome then
       let i := ((coords c.fromMail).getD (0,0)).2
       if age < 20*v.s.Q then
         Live.copy (transferOne v.s (low (if f i then postSlot else Slot.arg 1)) (low readSlot)
           (if f i then 0 else i*span v.s) 0 (span v.s) age)
       else v.payload false (whole readSlot) (whole (Slot.check r)) (age - 20*v.s.Q)
     else blank) = v.readBack c r age := by
  unfold Visit.readBack
  rcases c.fromMail with _|⟨i,j⟩
  · rfl
  simp only [coords, Option.map_some,Option.isSome_some,Option.getD_some,
    ↓reduceIte,inputForPacket,hr]
  by_cases h : f j.val = true <;> simp [h,operand,home]

def readBack (round : Form m 65 r) (age : Form m 75 a) :
    Schedule m 86 (fun x => (visit p x).readBack (signal x) (r x) (a x)) := by
  let pair := decoded m true
  let first := offeredAt m pair.slot
  let src := Form.choose (Flag.yes first) (Form.const postSlot) (Form.const (Slot.arg 1))
  let atPos := Form.choose (Flag.yes first) (Form.const 0)
    (pair.slot.mul (length m).widen).widen
  let move := Schedule.copy <| Flight.straight
    ((src.box (Flag.bit false)).widen (e := 78)) (Form.const (low readSlot))
    atPos.widen (Form.const 0) (length m).widen age
  let dst := TapeName.full ((Form.const 19).add round)
  let check := Schedule.payload p false (TapeName.fixed (whole readSlot))
    (dst.widen (e := 76)) (age.sub (Q m 20).widen)
  let work := branch 82 (age.lt (Q m 20).widen) move check
  exact (branch 84 (Flag.yes pair.present) work Schedule.stop).rename
    (fun t => back (visit p t) (signal t) (r t) (a t)
      (fun j => offered j t) (Instruction.offer t))

def restore (age : Form m 67 a) :
    Schedule m 99 (fun x => (visit p x).restore (signal x) (a x)) := by
  let pair := decoded m true
  let main := Schedule.copy <| Flight.spreading (pair.piece.widen (e := 67))
    (Form.const Slot.updated) (Form.const 0) age true
  exact (branch 97 (Flag.yes pair.present) main Schedule.stop).rename (by
    intro x
    simp only [pairs,entry,coords,Visit.restore,↓reduceIte]
    rcases (signal x).fromMail with _|⟨i,j⟩ <;> rfl)

theorem same (b : Bool) :
    (if b then assign (fun o =>
       (o.majority Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)).majority
         Slot.updated (Slot.check 0) (Slot.check 1) (Slot.check 2))
      else tally Slot.hold (Slot.vote 0)) =
      assign (fun o =>
        let y := o.majority Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)
        if b then y.majority Slot.updated (Slot.check 0) (Slot.check 1) (Slot.check 2)
        else y) := by
  cases b <;> rfl

def commit (m : ℕ) :
    Schedule m 56 (fun x => (visit p x).commit (signal x)) := by
  let full : Stencil m 1 (fun _ o =>
      (o.majority Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)).majority
        Slot.updated (Slot.check 0) (Slot.check 1) (Slot.check 2)) :=
    ⟨(Wiring.clear.vote Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)).vote
       Slot.updated (Slot.check 0) (Slot.check 1) (Slot.check 2),by
      intro x o
      rw [patch_vote,patch_vote,patch_nil]⟩
  let partialVote := Schedule.vote (m := m) (d := 0) (Form.const Slot.hold) (Slot.vote 0)
  let cond := (decoded m true).present
  exact (branch 54 (Flag.yes cond) (Schedule.act full) partialVote).rename (by
    intro x
    rw [afterValue]
    exact same (signal x).fromMail.isSome)

end
end Gacs.Paper.Uniform.Live.Calendar
