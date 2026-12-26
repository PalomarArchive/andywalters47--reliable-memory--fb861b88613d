module

public import Gacs.Paper.Frontier.WorkBandPassIn

/-! §19.5. The encoder on the staged receiver. A real recheck request reads its old operands through the same physical ports as the reader. Encode calls retain the original narrow implementation. -/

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
    {floorAge topAge : ℕ} (b : Serving.Deck j o lo hi pivot floorAge)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

open Pulse
def putCheck (s : Level) (v : Fin 3) (t i : ℕ) :=
  (Receiver.program ⟨s,i,t,.complement,false,whole Slot.decoded,whole (Slot.check v.val)⟩).narrow

def scheduledCheck (v : Live.Visit) (h : Warp.Index) (z : ℕ) :=
  Need.mk v.s v.addr z .complement false (whole Slot.decoded) (whole (Slot.check h.2.val))

theorem unchangedWriter (s : Level) (i d : ℕ) (h : Fin 6) (v : Fin 3) :
    putCheck s v d i = Syntax.execute (Header.atLevel s (Slot.check v.val))
      (Live.low (Slot.check v.val)) d i
      (Syntax.prepareNarrow (scheduledCheck (localVisit s i) (h,v) d)) := by
  let u := scheduledCheck (localVisit s i) (h,v) d
  have e : ¬ Receiver.pending u := fun k => Bool.false_ne_true k.2.1
  change Receiver.narrow u = _
  have allowed : Slot.check v.val < 30 := by unfold Slot.check;omega
  have f : ¬ Syntax.preserve u := Pulse.BusRun.release u rfl (.inl allowed)
  have q : Syntax.header u := by left; rfl
  rw [Receiver.narrow,ite_eq_right e,ite_eq_right (show u.scope.number ≠ 7 from (by decide : (0:ℕ) ≠ 7)),RelayVote.direct,ite_eq_right (show u.scope.number ≠ 3 from (by decide : (0:ℕ) ≠ 3)),ite_eq_right (show u.scope.number ≠ 4 from (by decide : (0:ℕ) ≠ 4)),Syntax.narrow,ite_eq_right f,ite_eq_left q];rfl

open scoped Control
variable {q t : Time}
include b

theorem writePulse (site : i < j.s.Q) (date : lo < q) (fin : t ≤ hi)
    (call : PhysicalRead j.A (point j o i) q t)
    (start : j.s.compute ≤ heightAt j o i q) (stop : heightAt j o i q + 1 < j.s.process)
    (sched : (localVisit j.s i).compute (Live.clock j.s (heightAt j o i q)) =
      (localVisit j.s i).comp false Slot.decoded (Slot.check u'.val) d)
    (ok : own k) (free : (putCheck j.s u' d i).move k = none)
    (legal : inputs (Serving.insidePort j.s i) ((putCheck j.s u' d i).action k)) :
    Serving.plane j o t i k =
      actBit (Parity.source (Serving.plane j o q) i) (Serving.plane j o q i k)
        ((putCheck j.s u' d i).action k) := by
  have tm : q ∈ Set.Icc lo hi := ⟨date.le,call.before.le.trans fin⟩
  let m := (j.cell (j.h (point j o i) q)).2
  have live : m.kind = .member := ((b.strip.rows _ tm).2.2 _ site).2
  obtain ⟨aux,adv,x,center,side,back⟩ := Serving.fromLine a j call
    ((b.strip.rows t ⟨date.le.trans call.before.le,fin⟩).2.2 _ site).2
    (Ballot.notCut b.strip site b.time _ tm)
  have rep := Serving.operands a j b site tm center.2 side
  have atSite := Serving.pitch a j (b.strip.rows _ tm) site
  have yes : x.center.head.member = true := by rw [center.1];exact decide_eq_true live
  have age : x.center.head.age = heightAt j o i q := by rw [center.1];rfl
  have pos : x.center.head.addr = ↑i := by rw [center.1];exact atSite
  let f := Need.mk j.s i d .complement false (whole Slot.decoded) (whole (Slot.check u'.val))
  have job : Live.Caller.selected j.s ⟨.guarded,305,aux⟩ x = {pending := some f} := by
    rw [Live.Caller.selected,Visit.issue,pos,age,yes]
    dsimp only
    rw [ite_eq_right (by omega : ¬(j.s.process ≤ heightAt j o i q ∧ heightAt j o i q < j.s.growing))]
    exact sched
  have tap : k < Live.Ribbon.count := by
    have := Pulse.bound ok;unfold Slot.boxes at this;unfold Live.Ribbon.count;omega
  have actual := Live.Caller.PulseIO.readerPin x j.s aux adv yes (by omega) (by omega) job ok free
  rw [center.2] at actual
  refine ((back k tap).trans actual).trans ?_
  by_cases silent : (putCheck j.s u' d i).action k = .keep
  · rw [show (scalarJob f (Receiver.program f).narrow).action k = .keep from silent,silent];rfl
  exact Pulse.depends legal silent rep _ _

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand


