module

public import Vote.Path
public import Gacs.Paper.Frontier.ChargePair
public import Gacs.Paper.Frontier.ChargeWave
public import Vote.Snapshot

/-! CLAUDE_1, 22 December 2026. The lab's ChargeWindows for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Banks.Patch
variable {h : Plan e} {i : ℕ} {u t v : Time} {bit value : Bool} {m : Fin 3}

theorem beforePass (h : Plan e) (r k : Fin 3) : h.cb r < h.pa k :=
  (h.compute r).right.ordered (h.process k).enter
    ((Nat.le_add_right _ _).trans_lt (Six.prior _ r k h.above.core.size))

theorem Reading.until (seen : Reading h t) : t < h.summit := by
  obtain ⟨_,p⟩ := seen.moment
  exact p.hi

theorem Reading.done (seen : Reading h t) (k : Fin 3) : h.pb k < t := by
  by_cases l : k = 2
  · subst k;exact seen.past
  have p : k < (2:Fin 3) := by omega
  exact ((h.process k).exit.ordered (h.process 2).enter
    ((Nat.le_add_right _ _).trans_lt (Six.between _ h.above.core.size p))).trans
      ((h.process 2).order.trans seen.past)

theorem Reading.available (seen : Reading h t) (on : i < j.s.Q) :
    Crossing.first j.s ≤ Any.age e i t ∧ Any.age e i t ≤ Crossing.tallyAt j.s := by
  have z := seen.age i on
  have p : Six.untilEnd j.s 2 = Crossing.first j.s := (Banks.cutTwo j.s 2).1
  have hi := (Crossing.relative j.s).2.1
  rw [p] at z
  unfold Any.age
  omega

/-- The two relevant command registers and body bits survive together
from the later of their two actual writes. -/
structure Found (h : Plan e) (i : ℕ) (bit value : Bool) (r : Fin 3) (u : Time) : Prop where
  road : Path h i u
  early : ∀ k, u < h.pa k
  when : age e i u = Banks.openAt j.s r + Pulse.fee j.s
  saved : stated j.s r bit value (age e i u) (mem e i u)

theorem Found.toLater (got : Found h i bit value r u) (le : u ≤ t)
    (last : t < h.summit) (early : age e i t + 1 < j.s.process) :
    stated j.s r bit value (age e i t) (mem e i t) := by
  refine got.road.advance le last (fun d y => d+1 < j.s.process → stated j.s r bit value d y) (fun _ => got.saved) ?_ early
  intro v dv d y inc up move saved hi
  exact keptOne got.road.on (funded j) (picked g).scale inc hi move (saved (by omega))


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
