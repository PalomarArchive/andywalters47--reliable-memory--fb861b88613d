module

public import Gacs.Paper.Frontier.ChargeBand

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks.Patch
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3900
set_option maxHeartbeats 1350000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot α β : ℕ} {r : Fin 3}
open Loading.Serving Pulse Pulse.BusRun
open scoped Control

open Parity.Height Cycle.Deposit

variable (b : Zone j o lo hi pivot α β)
section Activity
variable (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
include b on date

theorem contactOn (r : Ref) (ok : insidePort j.s i r) {side : Bool}
    (where' : r.1 = some side) :
    (readAt a j (Nineteen.place j.s o i) t).side side =
      j.h (point j o (Pulse.cell i r)) t := by
  let x := Nineteen.place j.s o i
  have eq : Gap15.near j.A x side = Nineteen.place j.s o (Pulse.cell i r) := by
    unfold Pulse.cell
    rw [where']
    cases side
    · have e := ok.2.1 where'
      cases i with
      | zero => omega
      | succ i => exact (j.pitch_next o i).2
    exact (j.pitch_next o i).1
  have row := b.strip.rows t date
  have live : member j.A (Gap15.near j.A x side) t := by rw [eq];exact (row.2.2 _ ok.2.2).2
  have m := j.raw_at (row.2.2 _ on).2 live (b.strip.safe i on _ date)
  rw [eq] at m
  exact m

theorem operandsOn {z : Ten.Input View}
    (center : z.center.old = Caller.bank a.frame j.n (j.h (point j o i) t))
    (side : ∀ r, (j.cell ((readAt a j (Nineteen.place j.s o i) t).side r)).2.kind = .member →
      Caller.Field.seen (z.side r) (Caller.bank a.frame j.n ((readAt a j (Nineteen.place j.s o i) t).side r))) :
    reads a j o i t z := by
  intro r ok
  have m : Parity.source (plane j o t) i r = plane j o t (Pulse.cell i r) r.2 :=
    Pulse.addresses (x:=fun _ => plane j o t) (t:=0) r
  rw [m]
  rcases w : r.1 with _|l
  · rw [Banks.ground _ ok.1 w,center]
    simp only [Pulse.cell,w,plane]
    rfl
  · have e := contactOn a j b on date r ok w
    specialize side l
    rw [e] at side
    have h := side ((b.strip.rows t date).2.2 _ ok.2.2).2
    rw [Banks.side _ ok.1 w h.1,h.2]
    rfl



omit date in
theorem seenAt (l : lo < q) (h : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v) :
    ViewOf a j o i q v (sampleAt a j o i q) := by
  have tm : q ∈ Set.Icc lo hi := ⟨l.le,call.before.le.trans h⟩
  have live : (j.cell (j.h (point j o i) q)).2.kind = .member := ((b.strip.rows _ tm).2.2 _ on).2
  have kept : (j.cell (j.h (point j o i) v)).2.kind = .member :=
    ((b.strip.rows v ⟨l.le.trans call.before.le,h⟩).2.2 _ on).2
  obtain ⟨adv,⟨head,old⟩,back⟩ := Caller.Field.preciseStep (n:=j.n) a call.called
    (show (j.cell (j.h (point j o i) v)).2.kind.live by rw [kept];decide)
    (Ballot.notCut b.strip on b.time _ tm).ne
  let z := sampleAt a j o i q
  have hh : z.center.head = face (j.cell (j.h (point j o i) q)).2 z.center.old.fresh := by
    exact head.trans (by rw [show z.center.old = Caller.bank a.frame j.n (j.h (point j o i) q) from old]; rfl)
  refine ⟨?_,?_,?_,old,operandsOn a j b on tm old (portsSeen a.frame j.n _),?_,adv,back⟩
  · rw [show (sampleAt a j o i q).center.head = _ from hh];exact decide_eq_true live
  · rw [show (sampleAt a j o i q).center.head = _ from hh];exact pitch a j (b.strip.rows _ tm) on
  · rw [show (sampleAt a j o i q).center.head = _ from hh];rfl
  intro pos
  have next : (readAt a j (Nineteen.place j.s o i) q).side true = j.h (point j o (i+1)) q :=
    contactOn a j b on tm (some true,0) ⟨Or.inl (by decide),by simp,pos⟩ rfl
  let x := readAt a j (Nineteen.place j.s o i) q
  have left : (a.frame.cell j.n (x.side true)).2.kind = .member := by
    change (j.cell ((readAt a j (Nineteen.place j.s o i) q).side true)).2.kind = _
    rw [next];exact ((b.strip.rows _ tm).2.2 _ pos).2
  obtain ⟨on',val⟩ := Caller.Field.port a.frame x left
  exact ⟨on',val.trans (congrArg (Caller.Field.terminal a.frame j.n) next)⟩

end Activity

variable (on : i < j.s.Q)
variable (l : lo < q) (h : v ≤ hi) (call : PhysicalRead j.A (point j o i) q v)
include b on l h call

theorem beforeStep {u : Option Need} (day : j.s.compute ≤ heightAt j o i q)
    (close : heightAt j o i q + 1 < j.s.process)
    (task : (visit j.s i).compute (Live.clock j.s (heightAt j o i q)) = {pending := u}) :
    EffectAt a j o i q v (order u) := by
  have y := seenAt a j b on l h call
  obtain ⟨adv,out⟩ := y.out
  intro k ok _ mv
  refine ((out k (count ok)).trans (before (s:=j.s) adv y.member (by rw [y.day];exact day)
    (by rw [y.day];exact close) ?_ ok mv)).trans ?_
  · rw [TailRails.station,y.addr,y.day];exact task
  · rw [y.old]; rfl

theorem afterStep (day : Protection.begin (visit j.s 0) ≤ heightAt j o i q)
    (last : heightAt j o i q < Protection.endAt (visit j.s 0)) :
    EffectAt a j o i q v (branch j.s i (heightAt j o i q)) := by
  have y := seenAt a j b on l h call
  obtain ⟨adv,out⟩ := y.out
  intro k ok p mv
  have f := TailRails.protectedRow (cfg:=cfg j.s) (s:=j.s) y.member
    (by rw [y.day];exact day) (by rw [y.day];exact last) adv
  rw [y.addr,y.day] at f
  refine ((out k (count ok)).trans (congrFun f k)).trans ?_
  refine (action (sampleAt a j o i q) _ ok p mv).trans ?_
  rw [y.old]; rfl

end
end Gacs.Paper.Frontier.WorkBand.Banks.Patch
