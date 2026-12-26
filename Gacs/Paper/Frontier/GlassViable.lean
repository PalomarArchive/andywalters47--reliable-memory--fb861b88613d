module

public import Gacs.Paper.Frontier.GlassPairs

/-! §§11.6,18–19.5. Each finite number of live upper calls is achievable. Use the same installed rule one floor higher, preparing only one more layer per induction. The chosen initial line is independent of all future coin calls. This is a prepared-input lemma, not a claim about homogeneous startup. -/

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

def viable (b : Bool) (v : Literal p m) (z : Higher s) (k : ℕ) :=
  ∀ f : ℕ → ℤ → Bool, ∀ j < k, Clean.live b (Turn.Powered.run (machine v) z f j)

private theorem grows (s : Level) (k : ℕ) : k < Scheduled.untilAt s k := by
  have q := stages s
  have busy : k ≤ s.U*k := Nat.le_mul_of_pos_left k (by omega)
  unfold Scheduled.untilAt zeroAt
  omega

def withTail (f : ℕ → ℤ → Bool) : ℕ → ℤ → Bool
  | 0 => fun _ => false
  | k+1 => f k

variable {g : Goal} {K : ℕ}

theorem achievable (a : Assembly.Sized g K (Syntax.literal 305 128)) (b : Bool) (n k : ℕ) :
    ∃ z : Higher (a.frame.lev n), viable b (Syntax.literal 305 128) z k := by
  let v := Syntax.literal 305 128
  induction k generalizing n with
  | zero =>
    exact ⟨Turn.Powered.start b (fun _ _ => false) (fun _ => false),fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨y,c⟩ := ih (n+1)
    let P := a.frame
    let s := P.lev (n+1)
    let spare : Extra s := fun _ _ _ => false
    let d := fun coins => enter (P:=P) (n:=n+1) a.scale (Clean.expand y) b coins spare
    let z : Higher (P.lev n) := (d (fun _ _ => false)).initialRow
    refine ⟨z,?_⟩
    intro f j h i
    have p : AtPeriod P (n+1) v (d (withTail f)) y a.scale k :=
      runs a (n+1) y b (withTail f) spare k (c (sampledAt _ s (withTail f)))
    have yes : j < Scheduled.untilAt s.next k := lt_of_le_of_lt (Nat.le_of_lt_succ h) (grows _ _)
    have here := p.paid j yes i
    exact ⟨by rw [show ((Turn.Powered.run (machine v) z f j) i).2.1.kind = .member from here.here];decide,here.bit⟩

theorem preparedRuns (g : Goal) (b : Bool) (n k : ℕ) :
    let a := frame305 g
    let v := Syntax.literal 305 128
    ∃ z : Higher (a.frame.lev n), viable b v z k ∧
      ∀ coins : ℕ → ℤ → Bool, ∀ spare : Extra (a.frame.lev n), ∀ j ≤ k,
        AtPeriod a.frame n v (enter (P:=a.frame) (n:=n) a.scale (Clean.expand z) b coins spare) z a.scale j := by
  intro a v
  obtain ⟨z,c⟩ := achievable a b n k
  refine ⟨z,c,fun coins spare j h => runs a n z b coins spare j ?_⟩
  exact fun i l => c (sampledAt _ _ coins) i (lt_of_lt_of_le l h)

end Ribbon
end
end Gacs.Paper.Frontier

