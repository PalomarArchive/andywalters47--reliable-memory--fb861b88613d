module

public import Gacs.Paper.Frontier.WorkBandSet

/-! §19.5. A local instruction applies to the actual tape during Compute, including the period’s first and last check readings. Reading and committing need not be simultaneous. -/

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
    {early : ℕ} (b : Serving.Deck j o lo hi pivot early)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

open Pulse
variable {q t : Time}
include b
theorem setAt (site : i < j.s.Q) (date : lo < q) (fin : t ≤ hi)
    (call : PhysicalRead j.A (point j o i) q t)
    (start : j.s.compute ≤ heightAt j o i q) (stop : heightAt j o i q + 1 < j.s.process)
    {cmd : Act} (ops : sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j o i q))) k cmd)
    (ok : own k) (legal : inputs (Serving.insidePort j.s i) cmd) :
    Serving.plane j o t i k =
      actBit (Parity.source (Serving.plane j o q) i) (Serving.plane j o q i k) cmd := by
  have tm : q ∈ Set.Icc lo hi := ⟨date.le,call.before.le.trans fin⟩
  have live : (j.cell (j.h (point j o i) q)).2.kind = .member :=
    ((b.strip.rows _ tm).2.2 _ site).2
  obtain ⟨aux,adv,x,center,side,back⟩ := Serving.fromLine a j call
    ((b.strip.rows t ⟨date.le.trans call.before.le,fin⟩).2.2 _ site).2
    (Ballot.notCut b.strip site b.time _ tm)
  have rep := Serving.operands a j b site tm center.2 side
  have yes : x.center.head.member = true := by rw [center.1];exact decide_eq_true live
  have age : x.center.head.age = heightAt j o i q := by rw [center.1];rfl
  have pos : x.center.head.addr = ↑i := by rw [center.1];exact Serving.pitch a j (b.strip.rows _ tm) site
  have tap : k < Live.Ribbon.count := by
    have := Pulse.bound ok;unfold Slot.boxes at this;unfold Live.Ribbon.count;omega
  have action := assigned x adv aux yes (by omega) (by omega) ok
    (cmd:=cmd) (s:=j.s) (by rw [age,pos];exact ops)
  rw [center.2] at action
  refine ((back k tap).trans action).trans ?_
  by_cases off : cmd = .keep
  · rw [off];rfl
  exact Pulse.depends legal off rep _ _

variable {start stop : ℕ}
theorem heldAt (site : i < j.s.Q) (slot : own k)
    (beg : j.s.compute ≤ start) (last : stop < j.s.process)
    (key : ∀ d, start ≤ d → d < stop →
      sets ((localVisit j.s i).compute (Live.clock j.s d)) k .keep) :
    Serving.fixed j o lo hi i start stop (Serving.pin j k) := by
  intro q t date fin call left right
  exact setAt a j b site date fin call (beg.trans left) (by omega) (key _ left right) slot trivial

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand

