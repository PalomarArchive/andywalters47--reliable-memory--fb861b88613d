module

public import Gacs.Paper.Uniform.CopyWay
public import Gacs.Paper.Uniform.Parcel

/-! I → F. Apply the protected-copy induction and the two-leg
bound to the actual §19 payload windows, mailboxes and displays.
Encoded transfers use reserveBits per mail item. Decoding is
separate from moving those items. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Twenty Strong
noncomputable section
variable (s : Level)

theorem three_windows : 3*span s ≤ s.Q := by
  rw [← spread s]
  exact Nat.mul_le_mul_right _ ((by decide : 3 ≤ 9).trans s.plan.wide)

/-- The wide track has room for both payload and parity.
Pad to Cap so a column consists of exactly P slices of the
bandwidth-width track. -/
theorem coded_size (b : 2 ≤ s.plan.h) :
    pay s.plan s.n + reserveBits s.plan s.n ≤ s.P * reserveBits s.plan s.n := by
  rw [show s.P * reserveBits s.plan s.n = cap s.plan s.n from integral_width _ _]
  change _ ≤ pay s.plan s.n + s.plan.h * width s
  exact Nat.add_le_add_left ((reserved s.plan s.n).2.trans (Nat.mul_le_mul_right _ b)) _

theorem block_size : span s / s.P = columns s :=
  Nat.mul_div_cancel_left _ (lengths s.plan s.n).2.2.1

def wide (i : Piece s) : Place s.Q (span s) where
  start := i.val*columns s
  w := s.P
  pos := (lengths s.plan s.n).2.2.1
  divides := dvd_mul_right _ _
  room := by
    rw [block_size,← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ i.isLt).trans_eq (physical s)

def slim (i : ℕ) (room : (i+1)*span s ≤ s.Q) : Place s.Q (span s) where
  start := i*span s
  w := 1
  pos := by decide
  divides := one_dvd _
  room := by rw [Nat.div_one,← Nat.succ_mul]; exact room

def drawer (m : Box s) := slim s m.val
  ((Nat.mul_le_mul_right _ m.isLt).trans (mail_fits s))

def display := slim s 0 (by simpa using fits s)
def scratch (i : Fin 3) := slim s i.val
  ((Nat.mul_le_mul_right _ i.isLt).trans (three_windows s))

/-- To-refresh, Updated and Temp-Payload-to-nb use a
narrow window on their respective tracks. The Pl-upd windows
can simultaneously occupy offsets 0, span and 2·span. -/
def unload (i : Piece s) (a : Place s.Q (span s)) (u : a.w = 1) :=
  (wide s i).way a (Or.inr u) (three_windows s)

def load (a : Place s.Q (span s)) (u : a.w = 1) (i : Piece s) :=
  a.way (wide s i) (Or.inl u) (three_windows s)

def toMail (i : Piece s) (m : Box s) := unload s i (drawer s m) rfl
def fromMail (i : Piece s) (m : Box s) := load s (drawer s m) rfl i
def showPort (i : Piece s) := unload s i (display s) rfl

abbrev Slice := Word (reserveBits s.plan s.n)
abbrev Stored := Fin (span s) → Slice s

/-- The same decoded packet is obtained after either
direction of transfer. The hypothesis specifies what the
source decodes to, not what the target decodes to. -/
theorem carried {a b : Place s.Q (span s)} (w : Way a b)
    (before after : Track (Slice s)) (d : Stored s → Word (width s.next))
    (x : Word (width s.next)) (old : d (a.unpack before) = x)
    (safe : w.guarded before after) : d (b.unpack after) = x := by
  rw [w.copy before after safe,old]

/-- The two commands of 19.11 can address the same mailbox.
Under protected delivery, the second copy consumes the value
posted by the first. -/
theorem relay (i j : Piece s) (m : Box s)
    (before middle after : Track (Slice s))
    (post : (toMail s i m).guarded before middle)
    (get : (fromMail s j m).guarded middle after) :
    (wide s j).unpack after = (wide s i).unpack before :=
  ((fromMail s j m).copy _ _ get).trans ((toMail s i m).copy _ _ post)

end
end Gacs.Paper.Uniform.Fabric
