module

public import Gacs.Paper.Frontier.WorkBandCheckValue

/-! §19.5. At the last vote call, each of the three old checks seen by the voter equals that check at its own crossing of pass end. The charge includes any delay between an operand read and its commit. -/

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
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : Serving.Deck j o lo hi pivot (Legal.enter j.s))

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

theorem endBounds (s : Level) (h : Fin 6) (room : 400000000 ≤ s.plan.R) :
    s.compute ≤ ballot s h ∧ ballot s h < leave s h ∧ leave s h < s.process := by
  have d := dates s h room
  have u := (stages s).1
  exact ⟨d.1.trans (Nat.le_add_right _ _),by rw [spanEnd];omega,
    d.2.1.trans_lt (d.2.2.1.trans_le ((Nat.le_add_right _ _).trans d.2.2.2.le))⟩

theorem storedBy (h : Fin 6) (v : Fin 3) :
    j.s.compute ≤ stored j.s h v ∧ stored j.s h v ≤ ballot j.s h := by
  have bound := (costCheck a j v).price
  have prior : j.s.compute ≤ writeAge j.s h v := (Warp.range (localVisit j.s 0) (h,v)).1
  refine ⟨?_,le_trans ?_ (lastCheck j.s h v)⟩ <;> unfold stored pulseStart Pulse.endAge <;> omega

theorem fromStored (h : Fin 6) (v : Fin 3) :
    enter j.s ≤ stored j.s h v := by
  obtain ⟨u,y,z,_⟩ := between a j h v
  exact ((u.trans (y.trans z)).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

variable (obs : Serving.Bounded j o lo hi c (enter j.s) (Warp.ready (localVisit j.s 0)))
include b obs

theorem heldWord (h : Fin 6) (v : Fin 3) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) (Slot.check v.val)
      (Serving.snap j o c (leave j.s h)) =
    Ribbon.canonical a.scale (Ribbon.readBand (a.headerWidth j.n) (bank h)
      (Serving.snap j o c (cycleAt j.s h))) := by
  have limit := endBounds j.s h b.room
  have ready := (storedBy a j h v).2
  have start := fromStored a j h v
  have finish := (dates j.s h b.room).2.1
  exact (wordHeld a j b obs (by unfold Slot.check;omega : Slot.check v.val < 30)
    start finish (ready.trans limit.2.1.le)
    (fun _ site lane => checkFixed a j b h v lane site)).trans (checkValue a j b obs h v)

theorem atBallot (h : Fin 6) (v : Fin 3) (lane : Bool) (site : i < j.s.Q)
    (range : t ∈ Set.Icc lo hi) (time : ballot j.s h ≤ heightAt j o i t)
    (before : t ≤ c i (leave j.s h)) :
    Serving.plane j o t i (Slot.box (Slot.check v.val) lane) =
      Serving.snap j o c (leave j.s h) i (Slot.box (Slot.check v.val) lane) := by
  have bound := endBounds j.s h b.room
  have ready := (storedBy a j h v).2
  have start := fromStored a j h v
  have finish := (dates j.s h b.room).2.1
  have order := ready.trans bound.2.1.le
  have law := checkFixed a j b h v lane site
  have after := Serving.beforeAt b obs site start (order.trans finish) range (ready.trans time)
  have fit : Pulse.own (Slot.box (Slot.check v.val) lane) :=
    Or.inl (railLow (by unfold Slot.check;omega) lane)
  rw [Serving.snap,ite_eq_left fit]
  exact (Serving.unchanged b obs site start finish law after before order).trans
    (Serving.unaltered b obs site start finish order law).symm

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand

