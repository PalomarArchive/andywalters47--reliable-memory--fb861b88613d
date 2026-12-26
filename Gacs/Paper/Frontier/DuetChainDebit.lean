module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainSites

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


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain

structure Change (j : MachineStage g) (o : ℤ) (a b u v : Time) : Prop where
  panel : Panel (g:=g) j o a b
  start : a+6600000000*j.s.high ≤ u
  next : u < v
  finish : v ≤ b
  steady : same (g:=g) j u v

namespace Change
variable (C : Change (g:=g) j o a b u v)
include C

/-- The cost of each broken joint is a lost endpoint on this
very change. There can be no loss of two joints on one endpoint. -/
theorem charge (h : m ∈ edges (g:=g) j o a u \ edges (g:=g) j o a v) :
    let k := if onRow (g:=g) j o m v then m+1 else m
    k ∈ holes (g:=g) j o v \ holes (g:=g) j o u := by
  obtain ⟨old,off⟩ := Finset.mem_sdiff.mp h
  obtain ⟨ok,atU⟩ := memLink.mp old
  have prior := pair atU
  simp only [Finset.mem_sdiff,memHole]
  split_ifs with left
  · refine ⟨⟨ok,fun right => off (memLink.mpr ⟨ok,?_⟩)⟩,fun bad => bad.2 prior.2⟩
    exact continueEdge C.panel C.next.le C.finish ok atU
      (C.steady.hold prior.1 left) (C.steady.hold prior.2 right)
  exact ⟨⟨ok.le,left⟩,fun bad => bad.2 prior.1⟩

theorem gap (h : i ∈ edges (g:=g) j o a u \ edges (g:=g) j o a v)
    (k : i+1 ∈ edges (g:=g) j o a u \ edges (g:=g) j o a v) :
    onRow (g:=g) j o (i+1) v := by
  have head := (memLink.mp (Finset.mem_sdiff.mp h).1).2
  obtain ⟨ok,tail⟩ := memLink.mp (Finset.mem_sdiff.mp k).1
  have age : a+j.s.high ≤ u :=
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _).trans C.start
  refine C.steady.protect (C.panel.lane (i+1) ok.le) ?_ age C.next C.finish ?_
  · intro D
    cases D
    · rw [west];exact C.panel.lane _ (by omega)
    rw [east];exact C.panel.lane _ ok
  intro D
  cases D
  · exact reverse.mpr head
  exact tail

theorem losses :
    (edges (g:=g) j o a u \ edges (g:=g) j o a v).card ≤
    (holes (g:=g) j o v \ holes (g:=g) j o u).card := by
  refine Finset.card_le_card_of_injOn
    (fun i => if onRow (g:=g) j o i v then i+1 else i)
    (fun i h => C.charge h) ?_
  intro i hi m hm e
  dsimp only at e
  split_ifs at e with p q q
  · omega
  · subst m
    exact (q (C.gap hi hm)).elim
  · subst i
    exact (p (C.gap hm hi)).elim
  exact e

end Change

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

