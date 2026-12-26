module

public import Gacs.Paper.Uniform.LiveBandLow

/-! §19.3 → §19.11. Each completed real encoding supplies the required physical check bits for the word found on its output tray. No relation with earlier trays is assumed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


open Pulse.BusRun

def Coded (v : Literal p m) (d : Seed s) (x : ℤ) (t A k : ℕ)
    (ok : Height.Scale s.plan r) (w : Body s.next) :=
  ∀ e : Label s.next r, mark v d x (e.addr A) t k true e.bit = e.value ok w

def Placed (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (q : Piece s.next)
    (ok : Height.Scale s.plan r) (w : Body s.next) :=
  ∀ e : Label s.next r, mark v d x (q.val*columns s.next+e.col:ℕ)
    t Slot.redun e.branch e.bit = e.value ok w

variable {A src dst : ℕ} {ok : Height.Scale s.plan r} {w : Body s.next}

theorem Coded.keep (a : Coded v d x n A k ok w) (b : Stays v d x n t k)
    (fit : Repair.enough s.next A) :
    Coded v d x t A k ok w :=
  fun e => (congrFun (b _ (e.inside ok fit) true) e.bit).trans (a e)

theorem occupied (q : Piece s.next) (e : Label s.next r) (ok : Height.Scale s.plan r) :
    Wave.inside s.next (q.val*columns s.next+e.col:ℕ) :=
  ⟨by omega,Int.ofNat_lt.mpr ((Nat.add_lt_add_left (e.legal ok) _).trans_le (sideSize q.isLt))⟩

theorem Placed.keep {q : Piece s.next} (a : Placed v d x n q ok w)
    (b : Stays v d x n t Slot.redun) : Placed v d x t q ok w :=
  fun e => (congrFun (b _ (occupied q e ok) e.branch) e.bit).trans (a e)

theorem known (room : Slot.boxes ≤ mailCount s) (l : dst < 30)
    (a : Pulse.BusRun.produced v d x ok A src dst n t) (low : tray v d x t dst A = w) :
    Coded v d x t A dst ok w := by
  let pos := Height.staging s.next A src dst
  let V := pos.bank (Pulse.atAge s.next (board v d x)) t
  have front : Front s.next V w := by
    subst w
    intro i _ j _ e
    erw [tray,Fabric.unpack s.next]
    funext h
    erw [lowBits room l]
    change _ = Pulse.atAge s.next (board v d x) h t (A+(s.next.P*i+j)) (Live.low dst)
    rw [← Nat.add_assoc]
    rfl
  have full := determined (s:=s.next) ok front
    (z:=Layout.dataWord (Height.degree s.next r) (Pulse.atAge s.next (board v d x))
      A (Height.half s.next) n (Live.low src) (Height.long s.next ok)) a
  intro e
  have f : V e.col (.redun e.branch) e.bit = e.value ok w :=
    (e.payload V).symm.trans (congrFun (congrArg (fun z => RS.Stripes.stripe (z e.g) e.h) full) e.k)
  erw [Bands.exactBit]
  unfold Label.addr
  rw [Height.twice s.next ok]
  exact f


end
end Gacs.Paper.Uniform.Live.Parity.Bands

