module

public import Gacs.Paper.Uniform.LiveParityScheduled

/-! §§19.3,19.11. Every scheduled contiguous payload
encoder produces the full product code in the two physical
output bands from the old low band of its real input. The
optional nonzero offset is used by the three-packet update. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {k i t r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

open Systematic.Repair
variable {root : Turn.seat s.next x = 0}
    {n N off A src dst : ℕ} {g : TableAt}
    (h : Colonies v D) (reads : TwoReads v D root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (w : SpanAt v y n N g)
    (time : off+2*fee s.next ≤ N)
    (job : ∀ i z : ℕ, z < 2*fee s.next → g (i:ℤ) (off+z) =
      (visitAt p s i).payload false (.bank src A) (.bank dst A) z)
include h reads md setup w time job

theorem begins_left :
    callsAt v D x (n+off) (piece s.next A src dst false) := by
  apply onSpan h reads md w _ (by omega)
  intro i u b
  have e : (visitAt p s i).code = fee s.next := by unfold visitAt;rw [setup];rfl
  rw [job i u (by omega),Visit.payload,e,decide_eq_false (not_le.mpr b),Nat.mod_eq_of_lt b]
  rfl

theorem begins_right :
    callsAt v D x (n+off+fee s.next) (piece s.next A src dst true) := by
  rw [Nat.add_assoc]
  apply onSpan h reads md w _ (by omega)
  intro i u b
  have e : (visitAt p s i).code = fee s.next := by unfold visitAt;rw [setup];rfl
  rw [Nat.add_assoc,job i _ (by omega),Visit.payload,e,decide_eq_true (by omega),
    Nat.add_mod_left,Nat.mod_eq_of_lt b]
  rfl

theorem codeword (cap : Slot.boxes ≤ mailCount s)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (a : A ≤ 2*Live.span s.next) (l : src < 30) (u : dst < 30) (e : src ≠ dst) :
    packet (Height.staging s.next A src dst) (Height.degree s.next r)
        (atAge s.next (board v D x)) (n+off+2*fee s.next) =
      (Stripes.code (Height.degree s.next r)
        (Stripes.payloadPlace (Height.long s.next ok) (Seed.width s))
        (Height.room s.next ok)).encode
        (Layout.dataWord (Height.degree s.next r) (atAge s.next (board v D x))
          A (Height.half s.next) (n+off) (Live.low src) (Height.long s.next ok)) := by
  rw [two_mul,← Nat.add_assoc]
  exact from_packet reads.cost cap ok codec a l u e
    (begins_left h reads md setup w time job) (begins_right h reads md setup w time job)


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

