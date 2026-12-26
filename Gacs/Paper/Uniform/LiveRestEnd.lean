module

public import Gacs.Paper.Uniform.LiveRestPacket
public import Gacs.Paper.Uniform.LiveProcStored

/-! §19.12. A genuine reset, at the unique physical call in the first Grow-to-Finish interval that crosses into age zero. Both the old ending test and the new member and age are checked. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval Control

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Rest
variable {root : Turn.seat s.next x = 0}


variable (h : Colonies v d) (a : Wave.inside s.next i)

theorem margin (s : Level) (a : Wave.inside s i) :
    date s i s.U < 132*(s.U+s.process) := by
  have st := stages s
  have k := sides _ _ a
  have := Fabric.available s
  unfold date
  omega

include h root a

theorem notYet (lo : date s.next i s.next.growing ≤ t)
    (hi : t+1 < date s.next i s.next.U) :
    Access.cut (d.site v x t i).blur = false := by
  have top := margin _ a
  have st := stages s.next
  have z := (h.sound t (by omega) (Wave.paidSince lo (by omega))).next_member (x+i)
  rw [Seed.position root a] at z
  rw [Access.cut,decide_eq_false_iff_not]
  intro c
  have n := z.age
  rw [next_blur] at c
  have age : Wave.count s.next i (t+1) % s.next.U = 0 := n.symm.trans c.2.2
  have r : 0 < Wave.count s.next i (t+1) ∧ Wave.count s.next i (t+1) < s.next.U := by
    unfold date at lo hi
    unfold Wave.count
    omega
  rw [Nat.mod_eq_of_lt r.2] at age
  omega

theorem crossing (e : t+1 = date s.next i s.next.U) :
    Access.cut (d.site v x t i).blur = true := by
  have top := margin _ a
  have st := stages s.next
  have o := h.sound t (by omega) (by have := Fabric.available s.next;unfold date at e;omega)
  have q := Turn.Cycling.ordered o.clock (x+i)
  have prev := o.clock (x+i)
  let r := Turn.Powered.controls (d.line v t)
  have old : (r (x+i)).2.core.val.age.val = s.next.U-1 := by
    rw [Seed.position root a] at prev
    exact prev.age.trans (by
      change Wave.count s.next i t % s.next.U = _
      rw [show t = date s.next i s.next.U-1 by omega,last_count _ _ (by omega),Nat.mod_eq_of_lt (by omega)])
  have due : (r (x+i)).2.marchWait.val = 1 := by
    rw [Seed.position root a] at prev
    refine prev.phase.trans ?_
    unfold date skew at e
    unfold Turn.owed
    split_ifs <;> omega
  have stop : Control.ending (Turn.triple r (x+i)) :=
    ⟨old,fun f => f.1 q.here,by have g : (Turn.triple r (x+i)).center.2.kind = .member := q.here; simp [Control.channel,g],.inl q.cold,
      Turn.Cycling.released o.clock old (by omega),fun _ _ => due,
      fun _ h => (Bool.false_ne_true (prev.live.symm.trans h)).elim⟩
  have z := o.next_member (x+i)
  rw [Seed.position root a] at z
  rw [Access.cut]
  apply decide_eq_true
  rw [Access.seen,next_blur]
  refine ⟨?_,z.here,z.age.trans ?_⟩
  · have k : (d.site v x t i).seen = Turn.triple r (x+i) := q.present
    exact k ▸ stop
  change Wave.count s.next i (t+1) % s.next.U = _
  rw [e,date_count,Nat.mod_self]

end Rest

end
end Gacs.Paper.Uniform.Live.Systematic
