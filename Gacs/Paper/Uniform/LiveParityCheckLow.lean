module

public import Gacs.Paper.Uniform.LiveParityUntouched
public import Gacs.Paper.Uniform.LiveParityCases

/-! §19.1. The low half of every completed check on the two real buses, with scalar truncation at the actual end of Rand. This is extracted from the same physical pulses that generated the codeword. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

variable {src dst start : ℕ} (c : Funded V (task y)) (cap : Slot.boxes ≤ mailCount s)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (l : src < 30) (h : dst < 30)
    (req : callsAt V D x start (BusRun.head s.next .complement (whole src) dst))
include c cap codec l h req

theorem prior (b : i < s.next.Q) (j : Lane s) :
    BusRun.bank V D x j (date s.next i (endAge s.next start)) i Header.prepared =
      inputBit j i (BusRun.bank V D x j (date s.next i start) i (Live.low src)) := by
  let t := date s.next i (endAge s.next start)-1
  have bound : date s.next i start ≤ t := by unfold t date endAge;omega
  have pulse : t+1 = date s.next i (endAge s.next start) := by unfold t date endAge;omega
  have slot (u : ℕ) (a : date s.next i start ≤ u) (z : u ≤ t) :=
    BusRun.prepare c cap codec l h req j b (t:=u)
      (by unfold Wave.count;unfold date at a;omega)
      (by unfold Wave.count;unfold t date endAge at z;unfold date at a;unfold endAge;omega)
  have e := (slot t bound le_rfl).2
  rw [pulse] at e
  exact e.trans (congrArg (inputBit _ _) (Pulse.steady _ bound
    (fun u a z => (slot u a z.le).1)))

include ok
theorem checkLow (b : i < s.next.Q) (j : Lane s) :
    BusRun.bank V D x j (date s.next i (start+Pulse.fee s.next)) i (Live.low dst) =
      inputBit j i (BusRun.bank V D x j (date s.next i start) i (Live.low src)) := by
  have o := Pulse.header (s:=s.next) ok h
  have e := heading (input:=whole src) codec (Or.inl h)
    (show scalarKind .complement from Or.inl rfl) j
  have f := BusRun.call c cap o req j _ e
  have m := (Pulse.phase o f).sent o.slots (i:=i) b
  rw [Nat.zero_add] at m
  rw [Pulse.rest o f b o.low,m]
  rw [Pulse.trace,Pulse.read _ o.src,Nat.mul_zero,Nat.add_zero]
  exact prior c cap codec l h req b j


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

