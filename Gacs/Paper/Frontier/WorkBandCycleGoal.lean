module

public import Gacs.Paper.Frontier.ProbeReplace
public import Gacs.Paper.Frontier.WorkBandProbe
public import Gacs.Paper.Frontier.WorkIsland

/-! Pinned clean cycle for Theorem 3.1, §§19–20. WorkBand.Cycle.Target is an obligation. No theorem here claims the machine meets it. Its clock clause rules out stalling without assuming a later switch. Its work clause uses the exact direct guard of the five Clear fields. Only the wider observation demands a common reading. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle

/-- What can be checked in the lower history at the entry date.
No later sample, clean future, shared phase, initialized computer,
fully occupied neighbors or correct future vote is part of entry. -/
def Entry (j : Stage D δ) (o : ℤ) (u : Time) :=
  captures j.r j.h o u ∧
  Nineteen.accepted j.r.tracks (block j.s j.L j.h o u) ∧
  j.U.L.present (content j.r.tracks (block j.s j.L j.h o u))

variable (owner : Installation) (goal : Goal)
   {j : Stage (owner.design goal) goal.val} (e : j.Task) (out : j.Output)

def watch := Probe.mk e (owner.frame goal j.n) (workTape owner goal j.n) out

/-- One tape and one choice of output for the four execution checks and Finish. -/
def Five :=
  let z := watch owner goal e out
  z.heard ∧ z.ticks ∧ z.service ∧ z.action ∧
    Twenty.finish j.r j.h e.x e.a e.v out.output

/-- In the wide guard the same input must have existed at one permitted date. -/
def Read :=
  Twenty.guarded j.r j.h e.x e.a true →
  ∃ t, e.u < t ∧ t+j.s.next.low/4 ≤ e.v ∧
    out.input = Ten.neighborhood j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x

/-- A stopped colony decodes to vacancy. A continuing colony reaches
the same physical entry predicate with exactly its computed value. -/
def Again :=
  decoded j.r j.h e.x e.v = out.output ∧
  (out.output = j.U.L.vacancy.vac ∨
    (Entry j e.x e.v ∧ content j.r.tracks (block j.s j.L j.h e.x e.v) = out.output))

def Run :=
  Entry j e.x e.u ∧ out.input.center = fromRow j.r j.h e.x e.u ∧
  Ten.clean j.U.L out.input ∧ Five owner goal e out ∧
  j.U.L.det out.output = j.U.Tr out.input ∧ Read owner goal e out ∧ Again owner goal e out

/-- Without a later switch in the antecedent, a clean wide window cannot
contain a complete upper dwell without progress. The direct guard prices
the lower bound on actual consecutive switches. -/
def Progress (j : Stage D δ) :=
  (∀ e : j.Task, e.clearWork → e.u+j.s.next.low ≤ e.v) ∧
  ∀ x y a, Twenty.guarded j.r j.h x a true → |y-x| ≤ (j.s.next.B:ℤ) →
    (∀ t z, ¬hitAt j.s j.L j.h x a true z t) →
      ¬Ten.long j.U.L (Twenty.times j.s) (decoded j.r j.h) y a

def Target (owner : Installation) : Prop :=
  ∀ g (j : Stage (owner.design g) g.val), Progress j ∧
    ∀ e : j.Task, e.clearWork → ∃ answer, Run owner g e answer

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
