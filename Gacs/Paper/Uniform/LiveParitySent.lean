module

public import Gacs.Paper.Uniform.LiveParityRequests

/-! §19.3. Read out the entire spread array at the end
of two issued encoding windows. This uses the physical command
and packet bit of each switch. The ingress is the actual starting
low band, wherever the spread was unloaded. -/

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

variable {A src dst start : ℕ} {b : Bool}
    (c : Funded v (task y)) (cap : Slot.boxes ≤ mailCount s)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (a : A ≤ 2*Live.span s.next) (l : src < 30) (h : dst < 30) (e : src ≠ dst)
    (sweep : callsAt v D x start (piece s.next A src dst b))

include c cap ok codec a l h e

include sweep in
theorem wide (j : Fin (Seed.width s)) :
    leading s.next start (board v D x j) ∧
    service s.next ((Height.staging s.next A src dst).table b)
      (Live.low dst) start (fee s.next) (board v D x j) := by
  have u := payload (s:=s.next) ok b a l h e
  have eq := pay (A:=A) (src:=src) codec h b j
  exact ⟨warm c cap u sweep (.wide j) eq,call c cap u sweep (.wide j) _ eq⟩

theorem from_packet
    (first : callsAt v D x start (piece s.next A src dst false))
    (second : callsAt v D x (start+fee s.next) (piece s.next A src dst true)) :
    packet (Height.staging s.next A src dst) (Height.degree s.next r)
        (atAge s.next (board v D x)) (start+fee s.next+fee s.next) =
      (Stripes.code (Height.degree s.next r)
        (Stripes.payloadPlace (Height.long s.next ok) (Seed.width s))
        (Height.room s.next ok)).encode
        (Layout.dataWord (Height.degree s.next r) (atAge s.next (board v D x))
          A (Height.half s.next) start (Live.low src) (Height.long s.next ok)) := by
  have g := wide c cap ok codec a l h e first
  have q := wide c cap ok codec a l h e second
  exact paid_payload (Height.allowed s.next ok a (by omega : src < 40) (by omega : dst < 40) e)
    (fun b => payload (s:=s.next) ok b a l h e)
    ⟨fun j => (g j).1,fun j => (q j).1,fun j => (g j).2,fun j => (q j).2⟩


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

