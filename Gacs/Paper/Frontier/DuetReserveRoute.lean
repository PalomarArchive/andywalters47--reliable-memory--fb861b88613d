module

public import Gacs.Paper.Frontier.DuetReserveGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}


namespace Storage
open Live.Desk.Wave.LocalCopy

/-- A courier deposit at any other bank or stack cannot write the
narrow utility coordinates, including on the physical floor. -/
theorem carry {o : Orders} {l : Leg}
    (h₀ : quietPort o (.bank (Slot.box Slot.util d)))
    (off : Place.bank (Slot.box Slot.util d) ≠ l.route.dst.place) (s : Level)
    (u : Ten.Input Courier) :
    quietPort (l.route.remember (l.step s u o).2) (.bank (Slot.box Slot.util d)) := by
  have a : Allocated s (.bank (Slot.box Slot.util d)) := by change Slot.box Slot.util d < 60;cases d <;> decide
  apply quietPort.act _ (quietPort.inner a _).2
  unfold Leg.step
  dsimp only
  split_ifs
  · exact h₀
  · exact h₀.act (quietPort.inner a _).1 _
  · unfold Copy.aligned
    split
    · exact h₀
    split
    next _ _ _ e => rw [e] at off; exact h₀.take off _
    next _ _ _ e => rw [e] at off; exact h₀.into off _
    · exact h₀
    exact h₀
  have save : ∀ (m : Mutation) (v : Bool),
      quietPort (l.route.dispatch m v o) (.bank (Slot.box Slot.util d)) :=
    fun m v => h₀.dispatch a l.route m v
  unfold Copy.receive
  split
  · exact save _ _
  split
  · exact save _ _
  split
  · exact save _ _
  next j e =>
    rw [e] at off
    exact (save _ _).take off _

def offAddress (d : Bool) (leg : Option Leg) :=
  ∀ l, leg = some l → Place.bank (Slot.box Slot.util d) ≠ l.route.dst.place

theorem clearRun (s : Level) (c : Copy) (t : ℕ)
    (off : Place.bank (Slot.box Slot.util d) ≠ c.dst.place) :
    offAddress d (c.run s t) := by
  intro l same
  unfold Copy.run Copy.route at same
  have buff : Place.bank (Slot.box Slot.util d) ≠ .bank (Slot.box Slot.buffer false) := by
    simp only [ne_eq,Place.bank.injEq]
    cases d <;> decide
  split_ifs at same <;> simp only [Option.map_some,Option.map_none,Option.some.injEq] at same
    <;> first | contradiction | (subst l;exact off) | (subst l;exact buff)

theorem spreadSafe (s : Level) (p t : ℕ) :
    offAddress d (Live.spread s p Slot.decoded 0 t false true) ∧
    offAddress d (Live.spread s p Slot.updated 0 t true) := by
  constructor <;> simp only [Live.spread, Bool.false_eq_true,ite_true,ite_false] <;> split
  · exact fun _ h => by contradiction
  · apply clearRun
    unfold unload
    split <;> dsimp only [Live.lane,Live.low,Live.high] <;> simp only [ne_eq,Place.bank.injEq] <;> cases d <;> decide
  · exact fun _ h => by contradiction
  apply clearRun
  unfold unload
  split
  · exact fun g => by contradiction
  simp only [Copy.reverse,Live.lane,ne_eq,Place.bank.injEq]
  cases d <;> cases (t / (20 * s.Q) != 1) <;> decide

end Storage

end
end Gacs.Paper.Frontier.Cradle.Glass

