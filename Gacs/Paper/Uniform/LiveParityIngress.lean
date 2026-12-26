module

public import Gacs.Paper.Uniform.LiveParitySource

/-! §19.1. At the real first gate all prepared inputs,
including the scalar truncation, equal the original low
work fields at entry into the window. -/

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

variable {start src dst : ℕ}

def old (v : Literal p m) (D : Seed s) (x : ℤ) (start src : ℕ)
    (j : Fin (Seed.width s+1)) (i : ℕ) :=
  inputBit (channel s j) i
    (atAge s.next (parallel v D x) j start i (Live.low src))

def original (v : Literal p m) (D : Seed s) (x : ℤ) (r start src : ℕ) :
    Block (Stripes.Row (Seed.width s+1) (Height.degree s.next r)) (Height.checks s.next) :=
  fun g => Stripes.bundle fun j k => old v D x start src j (54*s.next.P*g.val+k.val)

variable (c : Funded v (task y)) (cap : Slot.boxes ≤ mailCount s)
    (codec : p.codec = Syntax.program)
    (l : src < 30) (h : dst < 30)
    (req : callsAt v D x start (head s.next .complement (whole src) dst))
include c cap codec l h req

theorem ingress (b : i < s.next.Q) (j : Fin (Seed.width s+1)) :
    atAge s.next (parallel v D x) j (endAge s.next start) i Header.prepared =
      old v D x start src j i := by
  let t := date s.next i (endAge s.next start)-1
  have bound : date s.next i start ≤ t := by unfold t date endAge;omega
  have pulse : t+1 = date s.next i (endAge s.next start) := by unfold t date endAge;omega
  have slot (u : ℕ) (a : date s.next i start ≤ u) (z : u ≤ t) :=
    prepare c cap codec l h req (channel s j) b (t:=u)
      (by unfold Desk.Wave.count;unfold date at a;omega)
      (by unfold Desk.Wave.count;unfold t date endAge at z;unfold date at a;unfold endAge;omega)
  have e := (slot t bound le_rfl).2
  rw [pulse] at e
  exact e.trans (congrArg (inputBit _ _) (steady _ bound
    (fun u a z => (slot u a z.le).1)))

theorem starting (ok : Height.Scale s.plan r) :
    Header.raw (Height.checks s.next) (Height.degree s.next r) (54*s.next.P)
      (endAge s.next start) (atAge s.next (parallel v D x)) =
      original v D x r start src := by
  funext g
  apply Stripes.equal
  intro j;funext k
  rw [Header.raw,original,Stripes.stripe_bundle,Stripes.stripe_bundle]
  have b := Header.payable s.next ok (show dst < 40 by omega)
  exact ingress c cap codec l h req
    (Header.inside (show g.val < Height.checks s.next+8 by omega)
      (k.isLt.trans_eq b.size.symm) b.fit) j


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

