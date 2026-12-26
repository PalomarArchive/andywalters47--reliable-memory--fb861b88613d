module

public import Gacs.Paper.Uniform.LiveLocalSpread

/-! §§18.5,19.3,19.8. The whole packet, in the actual bit
order. Both ends are observations of the physical line.
The observations are at each column's own age. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

variable {q ℓ z j₀ j₁ j₂ : ℕ} {back : Bool}

variable {L : Place} {k : ℕ}

def sourceColumn (s : Level) (q j : ℕ) := q * columns s + j / s.P
def unitAt (j : ℕ) : Piece s :=
  ⟨j%s.next.P,Nat.mod_lt _ (Eleven.lengths s.next.plan s.next.n).2.2.1⟩

def packed (v : Literal p m) (d : Seed s) (x : ℤ) (n q : ℕ) :=
  Fabric.gather s.next fun j =>
    let i := sourceColumn s.next q j.val
    d.array v (x+i) (date s.next i n) (payloadAt (unitAt j.val))

def spreadBox (room : Slot.boxes ≤ mailCount s) (e : ℓ < Slot.buffer) : Box s :=
  ⟨low ℓ,smallBox room (by unfold Slot.buffer at e;unfold low Slot.box;change 2*ℓ+0<60;omega)⟩

def spreadWord (v : Literal p m) (d : Seed s) (x : ℤ) (n ℓ z : ℕ)
    (room : Slot.boxes ≤ mailCount s) (e : ℓ < Slot.buffer) :=
  Fabric.gather s.next fun j =>
    let i := z+j.val
    d.array v (x+i) (date s.next i n) (mailAt (spreadBox room e))

theorem atBank (v : Literal p m) (d : Seed s) (x : ℤ) (n k ℓ z : ℕ)
    (room : Slot.boxes ≤ mailCount s) (e : ℓ < Slot.buffer) :
    atSlice v d x n (lane (low ℓ) z) k =
      d.array v (x+↑(z+k)) (date s.next (z+k:ℕ) n) (mailAt (spreadBox room e)) := by
  change part (d.array v (x+↑(z+k/1)) (date s.next (z+k/1:ℕ) n)) (.bank (low ℓ)) (k%1) = _
  rw [Nat.div_one]
  exact part_box _ (spreadBox room e) _

theorem atStack (v : Literal p m) (d : Seed s) (x : ℤ) (n k q : ℕ) :
    atSlice v d x n ⟨q*columns s.next,.stack s.next.P⟩ k =
      d.array v (x+sourceColumn s.next q k) (date s.next (sourceColumn s.next q k) n)
        (payloadAt (unitAt k)) :=
  part_piece _ (unitAt k)


variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (dry : ∀ z, Bare (p.codec z).wide)
    (room : Slot.boxes ≤ mailCount s)
include h reads md dry room

variable (g : Fits s.next q ℓ z)
include g

theorem unloadPacket (run : Interval v y n (60*s.next.Q)
    (fun t => spread s.next q ℓ z t false)) :
    spreadWord v d x (n+60*s.next.Q) ℓ z room g.upper = packed v d x n q := by
  apply congrArg (Fabric.gather s.next)
  funext j
  have b := transferred h reads md dry room g run (by decide : 0 < 3)
  exact (atBank v d x _ _ _ _ room g.upper).symm.trans
    ((b j.val j.isLt).trans (atStack v d x _ _ _))

theorem loadPacket (run : Interval v y n (60*s.next.Q)
    (fun t => spread s.next q ℓ z t true)) :
    packed v d x (n+60*s.next.Q) q = spreadWord v d x n ℓ z room g.upper := by
  apply congrArg (Fabric.gather s.next)
  funext j
  have b := transferred h reads md dry room g run (by decide : 0 < 3)
  exact (atStack v d x _ _ _).symm.trans
    ((b j.val j.isLt).trans (atBank v d x _ _ _ _ room g.upper))

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

