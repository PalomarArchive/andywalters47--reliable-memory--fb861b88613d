module

public import Gacs.Paper.Uniform.LiveScalarHop

/-! §19.7. The relay is not a scratch register of the encoder. A sender may leave the preparation window before its right neighbor. Its last transmitted value then remains readable. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def horizon (p : Plan) (s : Level) := Draw.together p s + 264*s.Q

theorem range (p : Plan) (s : Level) (b : j < s.Q)
    (lo : Draw.together p s ≤ t) (hi : t < horizon p s) :
    Draw.beginAge p s ≤ Wave.count s j t ∧ Wave.count s j t < Draw.endAge p s := by
  have a : Wave.inside s j := ⟨by omega,by omega⟩
  have g := sides _ _ a
  have e : 42*s.Q ≤ Draw.length p s :=
    Nat.mul_le_mul_right _ (Nat.le_add_left 42 p.setup)
  unfold Wave.count Draw.endAge
  unfold horizon Draw.together at hi
  unfold Draw.together at lo
  omega

theorem gateTime (p : Plan) (s : Level) (b : j < s.Q) :
    Draw.together p s + j < date s j (brief p s) ∧
      date s j (brief p s) ≤ horizon p s := by
  have a : Wave.inside s j := ⟨by omega,by omega⟩
  have g := sides _ _ a
  unfold horizon Draw.together date brief Pulse.endAge;omega

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
include h reads md setup
variable (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program)
include cap ok codec
theorem frozen (b : j < s.next.Q)
    (lo : brief p s.next ≤ Wave.count s.next j t)
    (hi : Wave.count s.next j t < Draw.endAge p s.next) :
    registers v d x (t+1) j Systematic.relay = registers v d x t j Systematic.relay := by
  have A := Pulse.draw (s:=s.next) ok
  have eq := heading (input:=Track.rand) codec (.inr rfl)
    (show scalarKind .random from .inr (.inr rfl)) (Lane.narrow (s:=s))
  have u := BusRun.call reads.cost cap A (randomCalls h reads md setup) .narrow _ eq
  have cost : Wave.count s.next j t < Draw.beginAge p s.next + Pulse.fee s.next := by
    rw [length _ setup]; exact hi
  have use := u j b t lo cost Systematic.relay (by unfold own Systematic.relay Slot.work;omega)
  have free : clearAt (Syntax.execute (Header.atLevel s.next drawSlot) (Live.low drawSlot)
      (Wave.count s.next j t - Draw.beginAge p s.next) j {}) Systematic.relay := by
    unfold Syntax.execute
    split
    · exact ⟨rfl,rfl,rfl⟩
    dsimp only
    split
    next e => exact Warp.kept A b (.inr (by decide)) (by decide) (by change Systematic.relay ≠ Live.high drawSlot;decide) e.2
    exact ⟨rfl,rfl,rfl⟩
  rw [free.2.2] at use
  exact use

omit cap ok codec md setup h in
theorem first (lo : Draw.together p s.next ≤ t) (hi : t < horizon p s.next) :
    (Draw.state v d x t).2 = Draw.coin p d x := by
  have z : 0 < s.next.Q := by have := (stages s.next).1;omega
  have early := (range p s.next z lo hi).2
  have a : Wave.inside s.next 0 := ⟨by omega,by omega⟩
  have g := sides _ _ a
  have paid := (Draw.tailRoom (Draw.funded reads.cost)).trans (Wave.room _ 2).1
  have past : Draw.first p s.next < t := by
    unfold Draw.first date;unfold Draw.together Draw.beginAge at lo;omega
  exact congrArg Prod.snd (Draw.selected reads.cost root d past early
    (by unfold Wave.count at early;rw [Int.natCast_zero] at early;omega))


end
end Gacs.Paper.Uniform.Live.Parity.Scalar

