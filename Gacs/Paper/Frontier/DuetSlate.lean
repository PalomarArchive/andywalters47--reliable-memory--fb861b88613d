module

public import Gacs.Paper.Frontier.DuetDigit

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

abbrev Slate (j : Stage (Assembly.receiver.design g) g.val) :=
  Fin (checks j.s + 8) → RS.Wire.Row (degree j.s (Ribbon.receiver305 g).degree)

def oldAt (e : j.Task) := scanAt (Ribbon.receiver305 g) j e.x e.u
def priorAt (e : j.Task) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util (oldAt e)

/-- One symbol mask tracks the same physical bits across independently timed jobs. -/
def CarriesAt (e : j.Task) (s : Six.Schedule (completed e).window)
    (scar : Fin 2 → ℕ) (d : ℕ) (w : Slate j) :=
  ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    ∀ k : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
    let i := posAt j.s (Ribbon.receiver305 g).degree p k
    ∀ t, Beat e s i d t →
    Serving.plane j e.x t i (Slot.box Slot.util (laneAt j.s p)) = w p k

theorem CarriesAt.read {w : Slate j} {h : Fin 6} {k : Fin 3}
    (fixed : CarriesAt e s scar (cycleAt j.s h) w)
    (protect : Shield e s scar) (init : j.startBirth) (a : Round e s h k) :
    ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    Ribbon.wordAt (checks j.s) (degree j.s (Ribbon.receiver305 g).degree) Slot.util
      (Serving.snap j e.x a.c (readAge j.s h k)) p = w p := by
  intro p away
  funext l
  have c := protect.column init p away l
  obtain ⟨t,beat⟩ := c.staging a
  let lane := laneAt j.s p
  have own : Pulse.own (Slot.box Slot.util lane) := Or.inl (railLow (by decide : Slot.util < 30) lane)
  rw [digit,Serving.snap,ite_eq_left own]
  exact (c.beforeRead lane beat (a.beats c.on).1).trans (fixed p away l t beat)


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

