module

public import Gacs.Paper.Frontier.RecoverOperands
public import Gacs.Paper.Uniform.LiveRecoverPin

/-! §§9, 19.1. On a genuine Compute request before the Process vote the monitored register is the gate of the actual old operands, at every level including the physical bottom. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Serving
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
variable {lowAge highAge : ℕ}
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

open scoped Control
open Parity.Pulse
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
variable (b : Deck j o lo hi pivot lowAge)
variable {q v : Time} {l dst elapsed : ℕ} (on : i < j.s.Q)

include b on

theorem pulse (date : lo < q) (fin : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v)
    (start : j.s.compute ≤ heightAt j o i q) (stop : heightAt j o i q + 1 < j.s.process)
    (scheduled : (⟨j.s,i,305⟩ : Live.Visit).compute (Live.clock j.s (heightAt j o i q)) =
      (⟨j.s,i,305⟩ : Live.Visit).comp true l dst elapsed)
    (bound : own k) (free : (Frontier.Ribbon.requested j.s l dst elapsed i).move k = none)
    (legal : inputs (insidePort j.s i) ((Frontier.Ribbon.requested j.s l dst elapsed i).action k)) :
    plane j o v i k = actBit (Parity.source (plane j o q) i) (plane j o q i k)
      ((Frontier.Ribbon.requested j.s l dst elapsed i).action k) := by
  have tm : q ∈ Set.Icc lo hi := ⟨date.le,call.before.le.trans fin⟩
  have live : (j.cell (j.h (point j o i) q)).2.kind = .member :=
    ((b.strip.rows _ tm).2.2 _ on).2
  obtain ⟨aux,adv,z,center,side,back⟩ := fromLine a j call
    ((b.strip.rows v ⟨date.le.trans call.before.le,fin⟩).2.2 _ on).2
    (Ballot.notCut b.strip on b.time _ tm)
  have rep := operands a j b on tm center.2 side
  have atSite := pitch a j (b.strip.rows _ tm) on
  have h := Live.Caller.PulseIO.readerTick z (j.cell (j.h (point j o i) q)).2
    (Post.memory j o i q) center.1 center.2 live (heightAt j o i q)
    aux i l dst elapsed adv start stop rfl atSite scheduled bound free
  have tap : k < Live.Ribbon.count := by
    have := Pulse.bound bound;unfold Slot.boxes at this;unfold Live.Ribbon.count;omega
  refine ((back k tap).trans h).trans ?_
  by_cases off : (Frontier.Ribbon.requested j.s l dst elapsed i).action k = .keep
  · rw [show (Receiver.program ⟨j.s,i,elapsed,.complement,true,whole l,whole dst⟩).narrow.action k =
      .keep from off,off];rfl
  exact Pulse.depends legal off rep _ _

end
end Gacs.Paper.Frontier.WorkBand.Loading.Serving
