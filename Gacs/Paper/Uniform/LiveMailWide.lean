module

public import Gacs.Paper.Uniform.LiveMailBits

/-! §§18.1–19.8. Projection of actual decoded wide commands
at a member in the clean period. The wide source is the old
line at its true physical site, after the same §10 masking. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Frontier Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

open Twenty
open Strong (Word)

namespace Seed

abbrev width (s : Level) := (slots Access.fixed s).packet

def array (v : Literal p m) (d : Seed s) (z : ℤ) (t : ℕ) : Packets s (width s) :=
  (Upper.project s (slots Access.fixed s) (d.line v t z).2).2

def pack (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (i : ℤ) :=
  Twenty.bulk (Upper.alphabet s.next (Upper.aux s (slots Access.fixed s)))
    (Upper.project s (slots Access.fixed s)) (d.site v x t i).data

def activeOrder (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (i : ℤ) (o : Orders) :=
  expected ((slots Access.fixed s).bus s) (v.out (extra m) (suffix m) (d.site v x t i)) o

variable {η : ℕ} (clock : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) η)
    {y : Wave.Triple s}

include clock

theorem array_at (x i : ℤ) (j : Option Bool) :
    atSide (d.pack v x t i) j = d.array v (fromAddr (x+i) j) t := by
  cases j with
  | none => rfl
  | some a =>
    change (Upper.project s (slots Access.fixed s)
      ((d.site v x t i).blur.data.side a).2).2 = _
    rw [seen clock];rfl

theorem arrayNext (x i : ℤ) (b : Funded v (task y)) :
    d.array v (x+i) (t+1) =
    (Twenty.execute
      (d.activeOrder v x t i (p.call (d.site v x t i).blur).effect.orders) (d.pack v x t i)).2 := by
  have active : Boot.live (d.site v x t i) := by
    unfold Boot.live
    rw [member clock]; decide
  have g := (Control.with_result (d.site v x t i).old
    (d.site v x t i).old.center.2.result).remains active
  rw [Control.put_kind] at g
  have c := (v.command (extra m) (suffix m) (d.site v x t i) (b.shape _ rfl) g active.1).2
  let z := d.site v x t i
  have a : Upper.project _ _ (Table.output (machine v) z) =
      Twenty.execute ((z.slots.bus z.bottom).command (v.out (extra m) (suffix m) z))
        (d.pack v x t i) :=
    (machine v).correct calls z.bottom z.slots z.data (clean clock _ _)
  unfold z at a
  rw [c] at a
  exact congrArg Prod.snd a

theorem next_mail (x i : ℤ) (b : Funded v (task y)) (j : Box s) :
    d.array v (x+i) (t+1) (mailAt j) =
    (d.activeOrder v x t i (p.call (d.site v x t i).blur).effect.orders).sent
      (d.pack v x t i) j := by
  rw [arrayNext clock _ _ b]
  exact Fin.append_right _ _ j

end Seed


end
end Gacs.Paper.Uniform.Live.Desk.Wave

