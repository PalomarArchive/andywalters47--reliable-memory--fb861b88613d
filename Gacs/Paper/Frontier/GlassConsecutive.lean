module

public import Gacs.Paper.Frontier.GlassMosaic

/-! §§19.5,20.2. Use the two actual capture dates and all their columns. The earlier representative can be anywhere in its physical period, the later any time before the next Process. Neither is required to equal a preselected date. The middle observation need not have been inspected at all. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height
variable {s : Level} {r : ℕ}


open Live.Access Live.Desk Live.Desk.Wave Live.Systematic
open RS

open Systematic.Clean
open Live.Desk.Wave.Drainage

variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {z : Higher (P.lev n)} {k : ℕ}
variable {ok : Scale P.plan r} {room : Ribbon.Room (P.lev (n+1)) r}
  {u w : Time} {y : ℤ} {t : ℕ}
  {h : Gacs.Paper.History ℤ (P.floor (n+1)).S}


def seenDuring (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (x : ℤ) (k endTime : ℕ) (a : Block (P.floor (n+1)).S (P.lev (n+1)).Q) : Prop :=
  ∃ t, zeroAt (P.lev n).next k ≤ t ∧ t < endTime ∧ burst 21 2 a (window P n v d x t)

def covers (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (h : Gacs.Paper.History ℤ (P.floor (n+1)).S)
    (x y : ℤ) (k : ℕ) (u w : Time) : Prop :=
  seenDuring P n v d x k (zeroAt (P.lev n).next (k+1)) (rowBlock P n h y u) ∧
  seenDuring P n v d x (k+1) (Scheduled.untilAt (P.lev n).next (k+1)) (rowBlock P n h y w)

namespace AtPeriod
variable (step : AtPeriod P n v d z ok k) (after : AtPeriod P n v d z ok (k+1))
    (same : P.program.rules = (machine v).rules Template.calls)
    (alive : Clean.live d.paint (upperHistory v d.coins z k))
    (root : Turn.seat (P.lev n).next x = 0)
    (early : Nineteen.captures (wires P (n+1) ok room).reader h y u)
    (late : Nineteen.captures (wires P (n+1) ok room).reader h y w)
    (matchRows : covers P n v d h x y k u w)
include step after same alive root early late matchRows

theorem legal :
    let read := Nineteen.letter (wires P (n+1) ok room).reader.tracks
    Ten.allowed (P.floor (n+2)).L (P.floor (n+2)).Tr
      (read (rowBlock P n h y u)) (read (rowBlock P n h y w)) := by
  let s := (P.lev n).next
  obtain ⟨⟨i,ia,ib,ic⟩,⟨j,ja,jb,jc⟩⟩ := matchRows
  have a : zeroAt s (k+1) ≤ Scheduled.untilAt s (k+1) := Nat.le_add_right _ _
  have b : Scheduled.untilAt s (k+1) < zeroAt s (k+1+1) := by
    unfold Scheduled.untilAt;rw [offsetStep s (k+1)];have := stages s;omega
  have live := Clean.allowed alive
  have q := upperAt (P:=P) (n:=n) (z:=z) step.opens root
  have g : (projecting P n (Clean.expand (upperHistory v d.coins z k) x)).2.1.kind = .vac →
      projecting P n (Clean.expand (upperHistory v d.coins z k) x) = Upper.vacancy _ _ :=
    fun f => ((live x root).1.1 f).elim
  have g' : (projecting P n (Clean.expand (upperHistory v d.coins z (k+1)) x)).2.1.kind = .vac →
      projecting P n (Clean.expand (upperHistory v d.coins z (k+1)) x) = Upper.vacancy _ _ := by
    rw [← q]
    exact occupied (P:=P) (n:=n) (v:=v) (Draw.coin p step.opens.nextSeed x) (Systematic.valid _ live root).2
  have first := (step.atCapture early (after.paid i (ib.trans_le a)) root ia ib g ic).2
  have last := (after.atCapture late (after.paid j jb) root ja (jb.trans b) g' jc).2
  dsimp only
  rw [first,last,← q]
  exact permitted (d:=step.opens.nextSeed) same live root

end AtPeriod

end Ribbon
end
end Gacs.Paper.Frontier

