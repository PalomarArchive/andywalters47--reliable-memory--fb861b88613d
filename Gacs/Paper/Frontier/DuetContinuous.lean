module

public import Gacs.Paper.Frontier.DuetRetain

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Live.Parity

theorem reading (p : Record e r) (y : Fin 3) (on : i < j.s.Q) :
    let t := p.dates i (jobBegin j.s r y)
    t ∈ Set.Icc p.a p.b ∧ EarlyStrip.margin j p.a < t ∧
    Warp.ready (localVisit j.s 0) ≤ heightAt j e.x i t ∧
    heightAt j e.x i t + 1 < j.s.process := by
  have h := p.onTime on le_rfl (jobSpan (Ribbon.receiver305 g) j r y).2.1
  have eq : heightAt j e.x i (p.dates i (jobBegin j.s r y)) = jobBegin j.s r y := h.atAge
  dsimp only
  refine ⟨h.date,p.deck.heated on h.date.1 h.date.2 ?_,?_⟩
  · rw [eq]
    unfold WorkBand.threshold jobBegin
    dsimp only
    omega
  rw [eq]
  have late : jobEnd j.s r y + 2*j.s.Q ≤ copyEnd (localVisit j.s 0) r (dataSlot y) :=
    (jobSpan (Ribbon.receiver305 g) j r y).2.2
  have lim : copyEnd (localVisit j.s 0) r (dataSlot y) ≤ sendAge j.s r :=
    (Loading.room (Loading.paid (s:=j.s) 0 p.deck.room) r (dataSlot y)).2.2.1
  have endBound := (interval j.s r p.deck.room).2.2.1
  unfold sendAge Desk.begin at lim
  unfold resetAge at endBound
  unfold jobEnd at late
  have large := (stages j.s).1
  refine ⟨Legal.beforeReader j.s r y p.deck.room,?_⟩
  omega

/-- Two actual reads, anywhere in one dry strip, agree on every
rail used by the decoder, including parity symbols. -/
theorem continuous (p : Record e r) (q : Record e k) (prior : p.b < q.a)
    (b : j.RimStrip e.x p.a q.b h) (y : Fin 3) :
    p.before y = q.before y := by
  let A := Ribbon.receiver305 g
  symm
  apply Ribbon.shifted (s:=j.s)
  apply Post.packed (s:=j.s) A.scale
  intro i lane used
  have site := Post.fits A.scale used
  have inside : Pulse.own (Slot.box (sourceRail y) lane) :=
    Or.inl (Legal.railLow (sourceFit y) lane)
  simp only [Serving.snap,ite_eq_left inside]
  obtain ⟨a,hot,old,_⟩ := reading p y site
  obtain ⟨c,_,_,young⟩ := reading q y site
  have ord := a.2.trans (prior.le.trans c.1)
  have len := p.deck.time.trans (prior.le.trans q.within.2.1.le)
  refine retained y lane ord site ((Ballot.column b site len).during a.1 ord c.2) ?_
  intro t d
  have band := b.rows t ⟨a.1.trans d.1,d.2.trans c.2⟩
  refine ⟨old.trans (b.monotone site hot.le d.1 (d.2.trans c.2)),?_,Serving.pitch A j band site⟩
  exact lt_of_le_of_lt (Nat.add_le_add_right (b.monotone site (hot.le.trans d.1) d.2 c.2) _) young

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

