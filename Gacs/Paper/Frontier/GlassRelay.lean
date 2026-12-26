module

public import Gacs.Paper.Frontier.GlassEpoch

/-! §19.5. The induction invariant on one real lower history. At each common date require full encoding, the old sweeps' in-flight invariant, and actual clock and gate evidence. The base is the old cold start. The new evaluator is fed by real receipts on this same line, with no supplied upper decision. -/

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

structure AtPeriod (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (z : Higher (P.lev n)) (ok : Scale P.plan r) (k : ℕ) : Prop where
  word : intact P n v d (Clean.expand (upperHistory v d.coins z k))
    (Drainage.startAt (P.lev n).next k) ok
  opens : Scheduled.Ready v d k
  paid : ∀ t, t < Scheduled.untilAt (P.lev n).next k → Aligned v d t

namespace AtPeriod
variable {ok : Scale P.plan r}

theorem first (a : EmptyMail v d) (ini : intact P n v d (Clean.expand z) 0 ok) :
    AtPeriod P n v d z ok 0 := by
  have b := Scheduled.primary a
  refine ⟨?_,b,fun t e => b.clock t (Nat.zero_le t) e⟩
  rw [Drainage.zero]
  exact ini

variable (step : AtPeriod P n v d z ok k)
    (room : Ribbon.Room (P.lev (n+1)) r) (setup : p.setup = 305)
    (codec : p.codec = Syntax.program) (cap : Slot.boxes ≤ mailCount (P.lev n))
    (fund : ∀ y : Wave.Triple (P.lev n), Funded v (task y))
    (alive : Clean.live d.paint (upperHistory v d.coins z k))
include step room setup codec cap fund alive

theorem inputs (root : Turn.seat (P.lev n).next x = 0) :
    TwoReads v step.opens.nextSeed root (Systematic.triple (Clean.expand (upperHistory v d.coins z k)) x) := by
  let u := Clean.expand (upperHistory v d.coins z k)
  obtain ⟨clean,b⟩ := Systematic.valid u (Clean.allowed alive) root
  have seen := step.opens.pins root
  apply Warp.pinnedFrom ok codec (fund _) root step.opens.mode setup cap seen clean b ((Clean.allowed alive).ink root)
  intro i
  have a : Wave.inside (P.lev n).next i.val :=
    ⟨by omega,Int.ofNat_lt.mpr (i.isLt.trans (fund (Systematic.triple u x)).narrow)⟩
  have ini := supplies room step.word
  have got := step.opens.bits root a
  refine ⟨fun e => got.1.trans (lowBit ini root e),
    fun e => got.2.1.trans (lowBit ini (peer_root root false) e),
    fun e => got.2.2.trans (lowBit ini (peer_root root true) e),?_⟩
  exact fun j => seen _ a _ le_rfl (Systematic.limit a) j

theorem full : Colonies v step.opens.nextSeed :=
  fun _ root => ⟨_,step.inputs room setup codec cap fund alive root⟩

end AtPeriod

end Ribbon
end
end Gacs.Paper.Frontier

