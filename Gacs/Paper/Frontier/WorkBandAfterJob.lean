module

public import Gacs.Paper.Frontier.WorkBandWhichCall
public import Gacs.Paper.Frontier.RecoverPending

/-! §19.5. On the candidate corrected dispatcher all other argument registers are untouched, and even the matching reader is quiet after its last firing. This still concerns the staged dispatcher. -/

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


open Caller.Field Loading Loading.Recheck
open Live.Parity.Height Live.Recover
variable {g : Goal} {K : ℕ} {cfg : Plan} {reader : Literal cfg 128}
    (a : Assembly.Sized g K reader)
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot) (on : i < j.s.Q)


open Systematic
variable {d : ℕ}

theorem silentAdjacent (v : Live.Visit) (y : Fin 3) (side : Bool) (t : ℕ) :
    silentAt Receiver.program
      (v.work (.adjacent side) true (.adjacency side) (.adjArgument side) t)
      (argumentAddr y).val := by
  refine ⟨rfl,rfl,?_⟩
  let z : Need := ⟨v.s,v.addr,t,.adjacent side,true,.adjacency side,.adjArgument side⟩
  change Systematic.quiet (Receiver.narrow z) (argumentAddr y).val
  have off : ¬ Receiver.pending z := by
    intro e
    have h := e.1
    cases side <;> contradiction
  have standard : z.scope.number ≠ 7 := by cases side <;> simp [z, Scope.number]
  rw [Receiver.narrow,ite_eq_right off,ite_eq_right standard,RelayVote.direct]
  fin_cases y <;> cases side <;> exact ⟨rfl,rfl⟩

theorem silentData (r y z : Fin 3)
    (post : jobEnd j.s r y ≤ d) (site : i < j.s.Q) :
    silentAt Receiver.program
      ((localVisit j.s i).comp true (sourceRail z) (Slot.arg z.val)
        (d-slotOpen j.s r z)) (argumentAddr y).val := by
  have dst : Slot.arg z.val < 30 := by unfold Slot.arg;omega
  have src := sourceFit z
  refine ⟨rfl,rfl,?_⟩
  change Systematic.quiet
    (Ribbon.requested j.s (sourceRail z) (Slot.arg z.val) (d-slotOpen j.s r z) i)
    (argumentAddr y).val
  by_cases eq : y = z
  · subst z
    rw [Ribbon.requested,Receiver.chosen src dst,Int.toNat_natCast,
      Receiver.after (show 2*j.s.Q+3*jobCost j.s ≤ d-slotOpen j.s r y by
        change slotOpen j.s r y + 2*j.s.Q + 3*jobCost j.s ≤ d at post
        omega)]
    exact ⟨rfl,rfl⟩
  have away : (argumentAddr y).val ≠ 2*Slot.arg z.val := by
    fin_cases y <;> fin_cases z <;> first | decide | exact (eq rfl).elim
  have safe := Ribbon.clockQuiet (t:=d-slotOpen j.s r z) a.scale a.width
    (a.headerWidth j.n) src dst site
    (Or.inl ((argumentFit y).trans (by decide : 60 < 80))) away
  exact ⟨safe.1.2.2 _,safe.2⟩

theorem silentIssue (r y : Fin 3)
    (post : jobEnd j.s r y ≤ d) (endAt : d < resetAge j.s r) (site : i < j.s.Q) :
    silentAt Receiver.program ((localVisit j.s i).compute (Live.clock j.s d))
      (argumentAddr y).val := by
  have started : Wave.origin j.s r + Eval.unit j.s + Systematic.pre (localVisit j.s 0) r.val ≤ d :=
    by simp only [jobEnd,jobBegin] at post;omega
  rcases whichCall j.s i r started endAt with idle | ⟨side,t,adj⟩ | ⟨z,data⟩
  · rw [idle]; exact noJob
  · rw [adj]; exact silentAdjacent _ _ _ _
  rw [data]; exact silentData a j r y z post site
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
