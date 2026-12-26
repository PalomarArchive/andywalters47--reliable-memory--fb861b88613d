module

public import Gacs.Paper.Frontier.DuetSlate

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

def TruthAt (e : j.Task) (s : Six.Schedule (completed e).window) (h : Fin 6) :=
  ∀ k : Fin 3, ∀ a : Round e s h k,
    Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (bank h)
      (Serving.snap j e.x a.c (readAge j.s h k)) = priorAt e

def rebuilt (e : j.Task) : Slate j := Ribbon.canonical (Ribbon.receiver305 g).scale (priorAt e)

/-- Every intact check produces the same vote on each symbol outside
the mask. The actual tally can tolerate a different failed check per rewrite. -/
theorem Shield.promote {h : Fin 6} (protect : Shield e s scar) (init : j.startBirth)
    (util : bank h = Slot.util) (reads : TruthAt e s h) :
    CarriesAt e s scar (leave j.s h) (rebuilt e) := by
  intro p away l i t beat
  let A := Ribbon.receiver305 g
  have c := protect.column init p away l
  let lane := laneAt j.s p
  have stamp := c.stamp lane beat
  rw [util] at stamp
  refine stamp.trans ?_
  obtain ⟨skip,good⟩ := twoChecks g s h
  refine Ribbon.voted
    (fun k => Serving.plane j e.x t i (Slot.box (Slot.check k.val) lane)) _ skip ?_
  intro k ok
  obtain ⟨a⟩ := good k ok
  have vote := single g e.x h k a.deck a.dates
  dsimp only at vote
  rw [reads k a] at vote
  have row := congrFun (congrFun vote p) l
  have small : Slot.check k.val < 30 := by unfold Slot.check;omega
  have own : Pulse.own (Slot.box (Slot.check k.val) lane) := Or.inl (railLow small lane)
  rw [digit,Serving.snap,ite_eq_left own] at row
  exact (c.store lane (a.beats c.on).2 beat).trans row

/-- The second rewrite corrects from the first vote outside exactly the
same mask, with independent choice of which reader was interrupted. -/
theorem Shield.secondRewrite (protect : Shield e s scar) (init : j.startBirth)
    (first : CarriesAt e s scar (leave j.s 4) (rebuilt e)) :
    CarriesAt e s scar (leave j.s 5) (rebuilt e) := by
  have edge : leave j.s 4 = cycleAt j.s 5 := by
    simp only [leave,cycleAt,show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
    omega
  rw [edge] at first
  apply protect.promote init (by rfl)
  intro k a
  let A := Ribbon.receiver305 g
  have same := first.read protect init a
  refine (Ribbon.idempotent (s:=j.s) A.scale (A.headerWidth j.n) _ (x:=oldAt e) (l':=Slot.util) ?_).1
  refine burst_apart (β:=2) (t:=2) ⟨scar,?_⟩
  intro p ne
  by_contra miss
  exact ne (same p (fun n q => miss ⟨n,q⟩))


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

