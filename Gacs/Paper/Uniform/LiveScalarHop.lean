module

public import Gacs.Paper.Uniform.LiveScalarCpt

/-! §19.7. Each warm call supplies the relay and the scalar staging bit from the same old left input, or the retained sample at address zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def brief (p : Plan) (s : Level) := Pulse.endAge s (Draw.beginAge p s)

def released (v : Literal p m) (d : Seed s) (x : ℤ) (t j : ℕ) :=
  if j = 0 then (Draw.state v d x t).2 else registers v d x t (j-1) Systematic.relay

theorem passed (root : Turn.seat s.next x = 0) (b : j < s.next.Q)
    (clk : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t) (old : Bool) :
    actBit (BusRun.pin v d x t j) old (Systematic.forward j) = released v d x t j := by
  by_cases e : j = 0
  · subst j
    have a : Wave.inside s.next (↑(0:ℕ)) := ⟨by omega,by omega⟩
    have pos : (current (d.site v x t (↑(0:ℕ))).blur).head.addr = ↑(0:ℕ) := (Seed.located clk root a).1
    rw [Systematic.forward,ite_eq_left rfl,released,ite_eq_left rfl,actBit]
    change ((current (d.site v x t (↑(0:ℕ))).blur).old.retained &&
      (current (d.site v x t (↑(0:ℕ))).blur).head.addr == 0) = _
    rw [pos,Int.natCast_zero,beq_self_eq_true,Bool.and_true];rfl
  rw [Systematic.forward,ite_eq_right e,released,ite_eq_right e,actBit]
  exact seen_source clk (some false,Systematic.relay) ⟨by decide,fun _ => Nat.pos_of_ne_zero e⟩

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (codec : p.codec = Syntax.program)
include codec

theorem randTick (b : j < s.next.Q)
    (lo : Draw.beginAge p s.next ≤ Wave.count s.next j t)
    (hi : Wave.count s.next j t < brief p s.next) :
    registers v d x (t+1) j Systematic.relay = released v d x t j ∧
    registers v d x (t+1) j Header.prepared =
      if j = Desk.stem Access.fixed s.next then released v d x t j else false := by
  have req := randomCalls h reads md setup
  have tick {k : ℕ} := initial (k:=k) reads.cost codec (Or.inr (rfl : drawSlot = _))
    (show scalarKind .random from .inr (.inr rfl)) req b (t:=t)
  have q := (req _ b t lo (by unfold brief Pulse.endAge at hi; simp only [Pulse.fee,Visit.code];omega)).1
  have a := tick (show Pulse.own Systematic.relay by unfold Pulse.own Systematic.relay Slot.work;omega) lo hi
  have c := tick (show Pulse.own Header.prepared by unfold Pulse.own Header.prepared;omega) lo hi
  simp only [Syntax.prepareNarrow,Syntax.stop,BusRun.head,Scope.number,Int.toNat_natCast,
    ite_true,Orders.act,show Systematic.relay ≠ Header.prepared by decide,ite_false,written] at a c
  constructor
  · exact a.trans (passed root b q _)
  rw [c]
  change actBit (BusRun.pin v d x t j) (registers v d x t j Header.prepared)
    (if j = Desk.stem Access.fixed s.next then Systematic.forward j else Act.fill false) = _
  by_cases e : j = Desk.stem Access.fixed s.next
  · simp only [e,ite_true] at *
    exact passed root b q _
  simp only [ite_eq_right e];rfl


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

