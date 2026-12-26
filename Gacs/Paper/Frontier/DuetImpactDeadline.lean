module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactSettled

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

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

theorem untilSeen (ed : Edition (g:=g) j o i a w t)
    (start : w ≤ v) (done : v ≤ t) (row : cohort j.r j.h o v) :
    Edition (g:=g) j o i a w v := by
  refine ⟨ed.left,ed.right,row,?_,ed.low,fun x e u l r =>
    ed.threshold x e u l (r.trans done),ed.poll⟩
  refine ⟨ed.stretch.start,start,fun x e u z => ed.stretch.span x e u (z.trans done),?_,ed.stretch.dyed⟩
  intro x near
  obtain ⟨col,obs,live,stamp⟩ := ed.stretch.sc x near
  exact ⟨col.short done,fun _ date => obs _ ⟨date.1,date.2.trans done⟩,live,stamp⟩

/-- On a fully covered post-hit interval the ordinary birth grant
argument applies to every pitch. A settlement on that interval
would already have produced the correct first packet. -/
theorem beforeDeadline (long : PostEarly) : HitBefore := by
  intro g j o y t z q a w d i n mask clear init eval birth cap hit peak P code after
  have short : t < w+(j.s.compute:Time)*j.s.low := by
    by_contra! late
    obtain ⟨u,wu,early,recorded,full⟩ := long init birth.near cap.1 hit peak P after late
    obtain ⟨v,wv,vu,snap⟩ := P.settledRead wu (early.le.trans late) birth.1 recorded full
    have soon := vu.trans_lt early
    have last := soon.le.trans late
    have ink : Letters (g:=g) j o v (inkAt j o w) mask := by
      intro f away k m
      have ed := untilSeen (P.edition clear peak cap.1 f away k) wv last snap.1.2.2
      have site : m < j.s.Q := by
        have right := ed.right
        unfold Twelve.center at right
        unfold m;omega
      refine (localHold ed (P.seed site) ?_ _).trans (code f away k)
      intro b range _ p wp read _ mem
      have pv := read.before.trans_le range.2
      exact postYoung P birth.near hit after wp (pv.le.trans last) (pv.trans soon) site mem
    exact (soon.trans_le late).ne (seenLetters eval birth last snap ink)
  intro f away k m v date _ p start read _ mem
  have left := (clear.2 f away k).1
  have site : Caller.offset j.s f k < j.s.Q := by unfold Stage.inside at left;omega
  exact postYoung P birth.near hit after start (read.before.le.trans date.2)
    (read.before.trans (date.2.trans_lt short)) site mem

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

