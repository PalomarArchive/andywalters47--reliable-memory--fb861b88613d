module

public import Gacs.Paper.Uniform.LiveMailWide
public import Gacs.Paper.Uniform.LiveCmdProcess

/-! §§8.10–11 and 18.5. Actual physical advance dates for a
local Copy. At the call where the center advances, its neighbor
is at the same age or one ahead, never one behind. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


def active (s : Level) (n : ℕ) := s.process ≤ n ∧ n < s.growing

def during (s : Level) (i : ℤ) (n t : ℕ) :=
  date s i n ≤ t ∧ t < date s i (n+1)

def atEnd (s : Level) (i : ℤ) (n : ℕ) := date s i (n+1) - 1

theorem last (s : Level) (i : ℤ) (n : ℕ) :
    during s i n (atEnd s i n) ∧ atEnd s i n+1 = date s i (n+1) := by
  unfold during atEnd date;omega

theorem peerAge (s : Level) (n : ℕ) (a : i-1 ≤ j ∧ j ≤ i+1) :
    during s j n (atEnd s i n) ∨ during s j (n+1) (atEnd s i n) := by
  have e := Wave.near s i a
  unfold during atEnd date
  omega

theorem lengths (s : Level) (q : active s n) :
    s.compute ≤ n ∧ n+1 < s.U := by
  have g := stages s
  unfold active at q
  omega

theorem during.real (a : during s i n t) : count s i t = n := by
  unfold during date at a
  unfold count;omega

theorem during.late (a : during s i n t) (q : active s n) : 65*s.Q ≤ t :=
  warm ((lengths _ q).1.trans_eq a.real.symm)

theorem during.go (a : during s i n t) :
    count s i (t+1) = if t = atEnd s i n then n+1 else n := by
  unfold during date at a
  unfold count atEnd date
  split <;> omega

theorem during.time (a : during s i n t) (c : inside s i) (q : n < s.U) :
    t+1 < 132*(s.U+s.process) := by
  have e : s.Q ≤ s.compute := Fabric.available _
  have f := sides _ _ c
  have g := stages s
  unfold during date at a
  omega

theorem during.bounds (a : during s i n t) (q : active s n) :
    entry s i ≤ t ∧ t < date s i s.growing := by
  rw [entry_date]
  unfold active at q
  unfold during date at a
  unfold date;omega

theorem selected (clock : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t) :
    (d.site v x (t+1) i).data.center.2.1 =
      Control.put (Template.next (d.site v x t i).blur)
        (Eval.commit Uniform.device Tips (d.site v x t i).blur) := by
  exact (v.control (extra m) (suffix m) _ (Seed.clean clock x i)).trans (p.applied _)

variable (h : Colonies v d) (root : Turn.seat s.next x = 0) (a : inside s.next i)
    (q : active s.next n) (u : during s.next i n t)
include h root a q u

theorem age :
    (current (d.site v x t i).blur).head.age = n := by
  have q₁ := (lengths s.next q).2
  have clk := (h.sound t (by have := u.time a (by omega);omega) (u.late q)).clock
  have e := (Seed.located clk root a).2
  rw [u.real,Nat.mod_eq_of_lt (by omega)] at e
  exact e

theorem power :
    Access.adv (d.site v x t i).blur = decide (t = atEnd s.next i n) := by
  have q₁ := (lengths s.next q).2
  have e := u.time a (by omega)
  have c := (h.sound t (by omega) (u.late q)).clock
  have b := (h.sound (t+1) e ((u.late q).trans (Nat.le_succ _))).clock
  have next := selected (x:=x) (i:=i) c
  have present := Seed.member b x i
  erw [next,Control.put_kind] at present
  have value : (d.site v x (t+1) i).data.center.2.1.core.val.age.val =
      (if t = atEnd s.next i n then n+1 else n) := by
    have y := (Seed.located b root a).2
    rw [u.go,Nat.mod_eq_of_lt (by split <;> omega)] at y
    exact y
  erw [next,Control.put_core] at value
  have old : (d.site v x t i).blur.seen.center.2.core.val.age.val = n :=
    age h root a q u
  erw [Access.adv_eq,present,value,old]
  by_cases k : t = atEnd s.next i n <;> simp [k]

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
