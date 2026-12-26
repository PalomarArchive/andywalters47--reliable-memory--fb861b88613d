module

public import Gacs.Paper.Frontier.GlassPlate
public import Gacs.Paper.Uniform.LiveCleanSwitch

/-! §19.5. The lower block of each positive simulated floor is the site's causal projection, taken before testing the packets. Read it directly from the raw trajectory. The upper output likewise retains all and only the fields of the installed factor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height
variable {s : Level} {r : ℕ}


open Live.Access Live.Desk Live.Desk.Wave Live.Systematic
open RS

variable (P : Tower) (n : ℕ)
    {p : Access.Plan} {m : ℕ} (v : Literal p m) (d : Seed (P.lev n))
    (x : ℤ) (t : ℕ)

def window : Block (P.floor (n+1)).S (P.lev (n+1)).Q :=
  fun i => WidthZero.letter (P.lev n) (Physical.slots (P.lev n)) (d.line v t (x+i.val))

theorem atWindow (i : ℕ) (a : i < (P.lev n).next.Q) :
    (sites P (n+1) (window P n v d x t) i).narrow =
      (d.memo v x t i).narrow := by
  rw [sites,dite_eq_left (show i < (P.lev (n+1)).Q from a)]
  exact scalarObservation P n (d.line v t (x+i))

def projecting (z : Clean.Letter (P.lev n)) : (P.floor (n+2)).S :=
  WidthZero.letter (P.lev (n+1)) (Physical.slots _) z

theorem written (y : Wave.Triple (P.lev n)) (ok : Scale P.plan r) :
    symbols (P.lev (n+1)) ok (projecting P n (Clean.oneStep v (Draw.coin p d x) y)) =
      Scalar.response v d x y ok := by
  have e : padded (P.lev (n+1)) r (projecting P n (Clean.oneStep v (Draw.coin p d x) y)) =
      Scalar.bits v d x y r := by
    funext g k
    unfold padded
    erw [WidthZero.narrow (s:=P.lev (n+1)) (a:=Physical.slots _) (Clean.oneStep v (Draw.coin p d x) y)]
    rfl
  erw [symbols,e];rfl

variable {P n v d x} {y : Wave.Triple (P.lev n)}
    {root : Turn.seat (P.lev n).next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount (P.lev n)) (ok : Scale P.plan r)
    (codec : p.codec = Syntax.program)
include h reads md setup cap ok codec

theorem coded :
    encoded (p:=P) (n:=n+1) ok
      (window P n v d x (Rest.common (P.lev n).next))
      (projecting P n (Clean.oneStep v (Draw.coin p d x) y)) := by
  apply installed
  intro g k
  rw [written]
  have a := Scalar.inside (s:=(P.lev n).next) ok g k
  erw [atWindow P n v d x _ _ a]
  exact Scalar.published h reads md setup cap ok codec g k


end Ribbon
end
end Gacs.Paper.Frontier

