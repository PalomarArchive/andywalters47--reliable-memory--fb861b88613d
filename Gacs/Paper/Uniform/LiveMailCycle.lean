module

public import Gacs.Paper.Uniform.LiveMailSweep

/-! §18.1 → §19.3. Joining all complete and partial
sweeps, with an empty old line only at the first date. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}


private theorem emptyStream (s : Level) (k : Bool) (g : Data) (a : within s i) :
    stream s k g 0 i = none ∧ stream s k g (Mail.period s) i = none := by
  unfold within at a
  unfold stream Mail.rank Mail.period
  constructor <;> rw [ite_eq_right (by omega)]

private theorem finishLand (s : Level) (k : Bool) (o : Option Data) (g : Data)
    (a : within s i) :
    landed s k o g (Mail.period s) i = some (mark s k true g i) := by
  unfold within at a
  unfold landed Mail.index Mail.rank Mail.period
  rw [ite_eq_right (by omega),ite_eq_right (by omega),max_eq_left (by omega)]

variable {k : Bool} {f : Field} {r : ℕ}

theorem Sweep.turn (w : Sweep v d x k f r (Mail.period s.next)) :
    Sweep v d x k f (r+1) 0 := by
  constructor
  · intro j a
    rw [Nat.succ_mul,Nat.add_zero,w.sent _ a,(emptyStream _ _ _ a).2,(emptyStream _ _ _ a).1]
  intro j a
  rw [Nat.succ_mul,Nat.add_zero,w.received _ a,finishLand _ _ _ _ a,
    landed,ite_eq_left (by have := a.1;omega)]
  rfl

namespace EmptyMail
variable (h : EmptyMail v d) (root : Turn.seat s.next x = 0)
include h root

private theorem initial (k : Bool) (f : Field) : Sweep v d x k f 0 0 := by
  constructor
  · intro i a
    rw [Nat.zero_mul,Nat.add_zero,(emptyStream _ _ _ a).1]
    exact h.rack _ root _ (Mail.onto _ _ a) _ _ _
  intro i a
  rw [Nat.zero_mul,Nat.add_zero,landed,ite_eq_left (by have := a.1;omega)]
  exact h.rack _ (peer_root root k) _ (Mail.onto _ _ a) _ _ _

end EmptyMail

end
end Gacs.Paper.Uniform.Live.Desk.Wave

