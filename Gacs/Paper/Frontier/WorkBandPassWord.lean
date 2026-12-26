module

public import Gacs.Paper.Frontier.WorkBandVoteHeld

/-! §19.5. A whole Legalize pass on the real scheduled calls. For any starting bands, the actual source at exit is the canonical re-encoding of its normalized entry. Both parity and data are covered; every pitch can have its own observation dates. -/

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

variable (obs : Serving.Bounded j o lo hi c (enter j.s) (Warp.ready (localVisit j.s 0)))
include b obs

theorem stamped (h : Fin 6) (lane : Bool) (site : i < j.s.Q) :
    let x := Serving.snap j o c (leave j.s h)
    x i (Slot.box (bank h) lane) = Live.majority
      (x i (Slot.box (Slot.check 0) lane)) (x i (Slot.box (Slot.check 1) lane))
      (x i (Slot.box (Slot.check 2) lane)) := by
  obtain ⟨early,low,high⟩ := endBounds j.s h b.room
  obtain ⟨day,_,q,date,call,age⟩ := obs.cut i site _ (show enter j.s ≤ leave j.s h from (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (dates j.s h b.room).2.1
  have live : ballot j.s h ≤ heightAt j o i q := by omega
  have vote := votes i b.room live (by omega)
  have own : Pulse.own (Slot.box (bank h) lane) := Or.inl (railLow (bank_small h) lane)
  have inputs : Pulse.inputs (Serving.insidePort j.s i) (choice lane) := by
    refine ⟨?_,?_,?_⟩ <;> refine ⟨Or.inl ?_,by simp,site⟩ <;> cases lane <;> decide
  have out := setAt a j b site date day.2 call (early.trans live) (by omega)
    (vote.symm ▸ tallyVote h lane : sets
      ((localVisit j.s i).compute (Live.clock j.s (heightAt j o i q))) (Slot.box (bank h) lane)
        (choice lane)) own inputs
  have same (v : Fin 3) := atBallot a j b obs h v lane site
    ⟨date.le,call.before.le.trans day.2⟩ live call.before.le
  dsimp only
  rw [Serving.snap,ite_eq_left own]
  exact out.trans (congrArg₂ (fun x y => Live.majority x y
    (Serving.plane j o q i (Slot.box (Slot.check 2) lane))) (same 0) (same 1) |>.trans
    (congrArg (Live.majority _ _) (same 2)))

theorem passWord (h : Fin 6) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) (bank h)
      (Serving.snap j o c (leave j.s h)) =
    Ribbon.canonical a.scale (Ribbon.readBand (a.headerWidth j.n) (bank h)
      (Serving.snap j o c (cycleAt j.s h))) := by
  let w := localVisit j.s 0
  let x := Serving.snap j o c (leave j.s h)
  let t := 3*(w.gap+2*w.code)
  have elect : Ribbon.endorsements a.scale x (Ribbon.readBand (a.headerWidth j.n) (bank h)
      (Serving.snap j o c (cycleAt j.s h))) := by
    intro m bit
    exact ⟨0,fun v _ => congrFun (congrFun (heldWord a j b obs h v) m) bit⟩
  refine Eq.trans ?_ (Ribbon.selected (l:=bank h) a.scale w t le_rfl x _ elect)
  apply Post.packed (s:=j.s) a.scale
  intro i lane used
  rw [Ribbon.tallyOrder w t le_rfl]
  exact stamped a j b obs h lane (Post.fits a.scale used)

theorem passRead (h : Fin 6) :
    Ribbon.readBand (a.headerWidth j.n) (bank h) (Serving.snap j o c (leave j.s h)) =
    Ribbon.readBand (a.headerWidth j.n) (bank h) (Serving.snap j o c (cycleAt j.s h)) := by
  refine (Ribbon.idempotent (s:=j.s) a.scale (a.headerWidth j.n) _ ?_).1
  rw [passWord a j b obs h]
  exact (show ∀ w : Block (RS.Wire.Row (degree j.s a.degree)) (checks j.s+2*4), apart 4 w w by
    intro w;simp [apart,differences]) _

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand

