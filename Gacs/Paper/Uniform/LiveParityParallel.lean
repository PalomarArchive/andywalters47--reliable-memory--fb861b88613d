module

public import Gacs.Paper.Uniform.LiveParitySent

/-! §19.1 → §19.5. The header has one additional
scalar stripe after the full-width work fields. Every stripe
uses the same clock. At both the usual output and the separate
random bank this proves the check coordinates, conditional
only on the unmodified coding requests and the running clock. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

def channel (s : Level) (j : Fin (Seed.width s+1)) : Lane s :=
  Fin.lastCases .narrow (fun i => .wide i) j

def parallel (v : Literal p m) (D : Seed s) (x : ℤ) : Layout.Pass (Seed.width s+1) :=
  fun j => bank v D x (channel s j)

theorem scalar_bit :
    parallel v D x (Fin.last (Seed.width s)) = registers v D x := by
  simp only [parallel,channel,Fin.lastCases_last];rfl

theorem field_bit (j : Fin (Seed.width s)) :
    parallel v D x (Fin.castSucc j) = board v D x j := by
  simp only [parallel,channel,Fin.lastCases_castSucc];rfl

def paidAt {c : ℕ} (s : Level) (r start dst : ℕ) (Y : Layout.Pass c) :=
  Header.read (Height.checks s) (Height.degree s r) (54*s.P)
    (Live.low dst) (Live.high dst) (start+fee s) (atAge s Y)

variable {dst start : ℕ} {q : Scope} {input : Track}
    (c : Funded v (task y)) (cap : Slot.boxes ≤ mailCount s)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (kind : scalarKind q) (place : dst < 30 ∨ dst = drawSlot)
    (req : callsAt v D x start (head s.next q input dst))
include c cap ok codec kind place req

theorem simultaneously :
    paidAt s.next r start dst (parallel v D x) =
    (Stripes.code (Height.degree s.next r)
      (Header.identity (Height.checks s.next) (Seed.width s+1))
      (Height.header_room s.next ok)).encode
        (Header.raw (Height.checks s.next) (Height.degree s.next r) (54*s.next.P)
          (endAge s.next start) (atAge s.next (parallel v D x))) := by
  have o : Paid s.next (Header.atLevel s.next dst) (Live.low dst) (fee s.next) := by
    rcases place with a|rfl
    · exact header (s:=s.next) ok a
    exact draw (s:=s.next) ok
  have u : ∀ j, service s.next (Header.atLevel s.next dst) (Live.low dst) start
      (fee s.next) (parallel v D x j) :=
    fun j => call c cap o req (channel s j) _ (heading codec place kind _)
  rcases place with a|rfl
  · exact complete (s:=s.next) ok a u
  exact contribution (s:=s.next) ok u


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

