module

public import Gacs.Paper.Frontier.GlassRestart
public import Gacs.Paper.Uniform.LiveResumePins

/-! §§18–19. Axes of iteration. The observation dates begin at the prepared row and thereafter include the wave spread. The upper draws use the real root coin at the programmed instant of each period. The state function is iteration of the one literal rule. -/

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

def sampledAt (p : Access.Plan) (s : Level) (coins : ℕ → ℤ → Bool) (k : ℕ) (j : ℤ) :=
  coins (zeroAt s.next k + Draw.first p s.next) (Clean.anchor s j)

def upperHistory (v : Literal p m) (coins : ℕ → ℤ → Bool) (z : Higher s) (k : ℕ) : Higher s :=
  Turn.Powered.run (machine v) z (sampledAt p s coins) k

theorem beforeNext (s : Level) (k : ℕ) :
    Drainage.startAt s (k+1) = zeroAt s k + Rest.common s := by
  rw [Drainage.startAt,offsetStep,ite_eq_right (Nat.succ_ne_zero _),Rest.common,Nat.add_assoc]

theorem rooted {s : Level} (a : Turn.seat s.next x = 0) : ∃ i, x = Clean.anchor s i := by
  refine ⟨x/s.next.Q,?_⟩
  have e := Int.emod_add_mul_ediv x (s.next.Q:ℤ)
  unfold Turn.seat at a
  rw [a,zero_add] at e
  exact e.symm

theorem upperAt (cfg : Scheduled.Ready v d k)
    (b : Turn.seat (P.lev n).next x = 0) :
    outgoing v cfg.nextSeed (Clean.expand (upperHistory v d.coins z k)) x =
      Clean.expand (upperHistory v d.coins z (k+1)) x := by
  obtain ⟨i,rfl⟩ := rooted (s:=P.lev n) b
  rw [Clean.expand_anchor,outgoing,Clean.arguments]
  rfl

theorem shiftedWindow (cfg : Scheduled.Ready v d k) (x : ℤ) (t : ℕ) :
    window P n v cfg.nextSeed x t = window P n v d x (zeroAt (P.lev n).next k+t) := by
  unfold window
  rw [cfg.seedLine]

end Ribbon
end
end Gacs.Paper.Frontier

