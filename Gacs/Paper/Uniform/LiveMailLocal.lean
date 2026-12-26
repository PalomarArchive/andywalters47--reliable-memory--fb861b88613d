module

public import Gacs.Paper.Uniform.LiveMailMarks

/-! §18.1 / 18.3. Four cases of the local source handshake
on the same five actual fields. No phase counters enter it. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section

variable {s : Level} {k : Bool} {j : ℤ} {f : Field} {u : Ten.Input Card}

structure Sending (s : Level) (k : Bool) (j : ℤ) (u : Ten.Input Card) : Prop where
  bounds : within s j
  position : u.center.here.addr = place s k j
  member : u.center.here.member = true
  early : u.center.here.age < s.growing

abbrev source (s : Level) (u : Ten.Input Card) (k : Bool) (f : Field) :=
  sent s .guarded u k false f

def release (s : Level) (u : Ten.Input Card) (k : Bool) (f : Field) :=
  (u.center.here.addr == endAddr s k && turnFree s .guarded u k f) ||
    (forward s u k false f).any (fun q => (q.target:ℤ) == u.center.here.addr + dir k)

namespace Sending
variable (h : Sending s k j u)
include h

private theorem active :
    (!u.center.here.member || decide (s.growing ≤ u.center.here.age) ||
      (Reading.guarded == .literal && f == .pay)) = false := by
  simp [h.member,Nat.not_le.mpr h.early,show (Reading.guarded == Reading.literal) = false by rfl]

theorem inject (off : u.center.mail k false f = none) (on : release s u k f = true) :
    source s u k f = some (issued u.center.here f) := by
  unfold release at on
  simp only [source,sent,edit,post,off,h.active (f := f),on,Bool.not_false,Bool.false_eq_true,
    ↓reduceIte,Option.getD_some,Mutation.replace]

theorem gap (off : u.center.mail k false f = none)
    (fromBack : (incoming s u k false f).letter = none)
    (no : release s u k f = false) : source s u k f = none := by
  unfold release at no
  simp [source,sent,edit,post,off,h.active (f := f),no,move,fromBack,before,ordered,Mutation.replace]

variable {z : Stamp} (old : u.center.mail k false f = some z)
  (legal : ordered k (some z) (forward s u k false f) = true)
include old legal

omit h in
theorem held (wait : ack s u k false f z = false) : source s u k f = some z := by
  simp [source,sent,edit,post,old,move,reserveHead,wait,legal,before,Mutation.replace,
    show (Reading.guarded == Reading.literal) = false by rfl]

variable (yes : ack s u k false f z = true)
include yes

omit h in
theorem endMark (atLast : (z.target:ℤ) = endAddr s (!k))
    (clear : (incoming s u k false f).letter = none) : source s u k f = none := by
  cases g : (u.center.here.addr == (z.origin:ℤ) && u.center.here.addr == endAddr s (!k)) <;>
    simp [source,sent,edit,post,old,move,yes,legal,before,clear,g,Mutation.replace,reserveHead,atLast,
      show ordered (!k) (some z) none = true from rfl,
      show (Reading.guarded == Reading.literal) = false by rfl]
  split_ifs <;> rfl

theorem previous {a : Stamp} (moveIn : (incoming s u k false f).letter = some a)
    (back : ordered (!k) (some z) (some a) = true) (inside : j ≠ 0) :
    source s u k f = some a := by
  have l : (u.center.here.addr == endAddr s (!k)) = false := by
    rw [h.position]
    exact beq_eq_false_iff_ne.mpr (mt (trailing _ _ _).mp inside)
  simp [source,sent,edit,post,old,move,yes,legal,before,moveIn,reserveHead,l,back,Mutation.replace,
    show (Reading.guarded == Reading.literal) = false by rfl]

end Sending

end
end Gacs.Paper.Uniform.Live.Mail


