module

public import Gacs.Paper.Control.Motion
public import Gacs.Paper.S17.DoomStone

/-! Dawn, an extra local Heal convention. At a member's age-zero
maintenance the old mark is cleared. The program decision still takes
priority and the growth mask still uses the original old operand. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Dawn
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open scoped Classical
noncomputable section

variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

theorem noDecision (zero : (cells i).center.age.val = 0) : ¬Control.decision i := by
  have q := (stages s).1
  have room := (Seventeen.decision_room s).1
  rintro ⟨age,_⟩
  omega

/-- On the malformed input which changes, even a stale growth bit
remains masked. There is no extra growth permission. -/
theorem stillMasked (mem : i.center.2.kind = .member)
    (zero : (cells i).center.age.val = 0) (marked : (cells i).center.doomed = true) :
    (liveCore i).val.doomed = false ∧ (liveCore i).val.growing = fun _ => false := by
  have low : (cells i).center.age.val < s.Q := by have := (stages s).1; omega
  have keep := (start_retained i low).trans marked
  simp only [liveCore,ite_eq_right (noDecision zero),ite_eq_left mem,headDoom_zero i mem zero,
    keep,Bool.not_true,Bool.false_and,and_self]

/-- A surviving physical member has no marked output when its real
center input had age zero, regardless of movement or the signed shift. -/
theorem step (f : Control.Follows i d)
    (mem : i.center.2.kind = .member) (kept : d.kind = .member)
    (zero : (cells i).center.age.val = 0) : d.core.val.doomed = false := by
  have live : i.center.2.kind.live := by rw [mem]; trivial
  have next : d.kind.live := by rw [kept]; trivial
  have notEnd : ¬Control.ending i := by
    have q := (stages s).1
    have size : 4*s.Q ≤ s.U := le_add_self
    rintro ⟨cut,_⟩
    change (cells i).center.age.val = s.U-1 at cut
    omega
  have head := f.head next.1
  rw [((f.survivor live next).2.resolve_right (fun endAt => notEnd endAt.1)).2] at head
  have fate := congrArg Head.doomed head
  change d.core.val.doomed = if Control.decision i then i.center.2.result.doomed else headDoom i at fate
  rw [ite_eq_right (noDecision zero),headDoom_zero i mem zero] at fate
  exact fate

end
end Gacs.Paper.Frontier.Cradle.Glass.Dawn
