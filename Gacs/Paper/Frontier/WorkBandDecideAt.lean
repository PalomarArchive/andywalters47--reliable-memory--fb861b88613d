module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandDecision

/-! §14. The stored decision before every physical Process call agrees with the common word. This covers repeated calls and contains no premise on an earlier result register. -/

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


namespace Decision
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots
variable {arg : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

include b
theorem ready (data : Two j o lo hi arg) (clean : j.proper arg)
    (on : i < j.s.Q) (time : t ∈ Set.Icc lo hi)
    (phase : j.s.process ≤ heightAt j o i t) :
    (j.cell (j.h (point j o i) t)).2.result = Eval.marked (j.U.Tr arg).1 := by
  let y := point j o i
  have orig := b.run on
  have run : MemberRun j.A y lo t := ⟨j.ground,time.1,fun _ h =>
    orig.live _ ⟨h.1,h.2.trans time.2⟩,fun _ h => orig.tests _ ⟨h.1,h.2.trans time.2⟩⟩
  have small := openingBelow b.strip on b.room b.start b.time
  have upper : j.s.process < ageAt j y t + 1 := Nat.lt_succ_of_le phase
  obtain ⟨u,v,after,before,call,last,_,result,_⟩ := sourceAt run
    (fun _ h => Ballot.notCut b.strip on b.time _ ⟨h.1,h.2.trans time.2⟩)
    j.s.process 1 (fun q => (j.cell q).2.result)
    (fun s => Live.decision (Caller.bank a.frame j.n (j.h y s)).votes)
    (by
      intro g k h diff
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) g run h diff
      refine ⟨u,act,eq,fun _ => ?_⟩
      have live : (j.cell (j.h y (g.date (k+1)))).2.kind = .member :=
        run.live _ ⟨(g.point h).1,(g.point h).2.1⟩
      exact Caller.recorded a j (x:=j.h y u) ⟨_,rfl,act.called⟩ (live.trans_ne (by decide)))
    small upper
  exact result.symm.trans (correct a j b data clean on
    ⟨after.le,call.before.le.trans (before.trans time.2)⟩ last)

end Decision

end
end Gacs.Paper.Frontier.WorkBand
