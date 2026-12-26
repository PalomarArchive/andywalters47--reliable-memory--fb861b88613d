module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainMature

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

/-- A surviving member and its missing side at the beginning
of a short stretch with a level score. -/
structure Ramp (j : MachineStage g) (o : ℤ) (a b u v : Time) (i : ℕ) (D : Bool) : Prop where
  panel : Panel (g:=g) j o a b
  start : a+6600000000*j.s.high ≤ u
  level : flat (g:=g) j o a b u v
  span : v ≤ u+145000000*j.s.high
  cap : i ≤ 128
  inside : if D then i < 128 else 0 < i
  life : staysOn (g:=g) j o (siteAt (g:=g) j o i) u v
  lack : ¬firm (g:=g) j o (siteAt (g:=g) j o i) D a u

def nextTo (i : ℕ) (D : Bool) := if D then i+1 else i-1

theorem lower (L : Lane (g:=g) j o x a b)
    (early : startRim j.s a < u) (paid : u ≤ v) (vb : v ≤ b)
    (life : staysOn (g:=g) j o x u v) :
    loadAt j.fields ⟨x,v⟩ ≤ loadAt j.fields ⟨x,u⟩ := by
  have before := (warmRim j.s a).1.trans early
  have here (t) (d : t ∈ Set.Icc u v) : (atCell j.A ⟨x,t⟩).kind.live := by
    rw [show (atCell j.A ⟨x,t⟩).kind = .member from (life _ d).2]
    trivial
  apply L.column.held_nonrise j.clearClock _ paid vb (here _ ⟨le_rfl,paid⟩)
    (fun z e _ => here z ⟨e.1.le,e.2⟩)
    (L.see _ ⟨le_self_add.trans early.le,paid.trans vb⟩) L.short
  rw [L.column.high]
  exact before

namespace Ramp
variable (ramp : Ramp (g:=g) j o a b u v i D)
include ramp

theorem adjacent :
    near j.A (siteAt (g:=g) j o i) D = siteAt (g:=g) j o (nextTo i D) ∧ nextTo i D ≤ 128 := by
  have ok := ramp.inside
  have lim := ramp.cap
  cases D
  · change 0 < i at ok
    cases i with
    | zero => omega
    | succ n => exact ⟨west j o n,by simp [nextTo];omega⟩
  exact ⟨east j o i,ok⟩

theorem peer : Lane (g:=g) j o (near j.A (siteAt (g:=g) j o i) D) a b := by
  rw [ramp.adjacent.1]
  exact ramp.panel.lane _ ramp.adjacent.2

theorem beginAt : beginRim j.s a ≤ u :=
  (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 6600000000)
    zero_le) _).trans ramp.start

theorem mid (atT : t ∈ Set.Icc u v) :
    ¬endCell D (atCell j.A ⟨siteAt (g:=g) j o i,t⟩).toHead := by
  let x := siteAt (g:=g) j o i
  have pos : x = o+(slot j.s i:ℤ)*j.s.B := rfl
  have q : (atCell j.A ⟨x,t⟩).addr.val = (slot j.s i:ℤ) := by
    simpa using matchPitch (c:=atCell j.A ⟨x,t⟩) pos (ramp.life t atT).1 0 (by simp [x])
  unfold endCell Twelve.index
  rw [q]
  have lim := ramp.cap
  have := reach_modulus j.s
  have inner : 0 < (slot j.s i:ℤ) ∧ (slot j.s i:ℤ)+1 < j.s.Q := by
    simp only [slot,Twelve.center];omega
  have cap : (slot j.s i:ℤ) < j.s.Q := by omega
  rw [Int.emod_eq_of_lt inner.1.le cap]
  change (slot j.s i:ℤ) ≠ Twelve.endAddr j.s D
  cases D <;> simp only [Twelve.endAddr, Bool.false_eq_true, ↓reduceIte] <;> omega

end Ramp


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

