module

public import Gacs.Paper.Uniform.LiveRandomJob
public import Gacs.Paper.Uniform.LiveSystematic
public import Gacs.Paper.Uniform.LiveSeparation

/-! §19.7. Project actual narrow orders onto the relay
and systematic code bit. Neither observes the broad payload.
Retain both bits after the last broadcast request. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Draw
variable {root : Turn.seat s.next x = 0}


def marks (m : Thread) := (m relay, m randOut)
def drive (p : Plan) (s : Level) (i : ℤ) (k : ℕ) :=
  if k < endAge p s then some (request p s i k) else none

def pair (i : Ten.Input View) (o : Orders) (seen : Bool → Bool) (n : Option Need) :=
  marks (weave i (visible (narrowRow o ((n.map wires).getD {}) n) seen))

def emit (s : Level) (j : ℤ) (b : Bool) : Bool × Bool :=
  (b, if j.toNat = Desk.stem Access.fixed s then b else false)

def oldBit (i : Ten.Input View) (j : ℤ) :=
  if j.toNat = 0 then lines i.center Ribbon.rand else (i.side false).old.narrow relay

variable (b : Ten.Input View) (o : Orders) (seen : Bool → Bool)

theorem quiet : pair b o seen none = marks b.center.old.narrow :=
  Prod.ext (isolated b o {} seen none relay (by decide) (by decide) trivial)
    (isolated b o {} seen none randOut (by decide) (by decide) trivial)

private theorem prime (h : seen false = true) (p : Plan) (s : Level) (i : ℤ) (k : ℕ) :
    pair b o seen (some (request p s i k)) = emit s i (oldBit b i) := by
  change marks (weave b (visible (merge (mirror o) (broadcast (request p s i k))) seen)) = _
  have a : Ribbon.stored relay = true := by decide
  have g : Ribbon.stored randOut = true := by decide
  have w : relay ≠ randOut := by decide
  have r : lines (b.side false) relay = (b.side false).old.narrow relay := rfl
  have win :
      broadcast (request p s i k) = (({} : Orders).act relay (forward i.toNat)).act randOut
        (if i.toNat = Desk.stem Access.fixed s then forward i.toNat else .fill false) := rfl
  rw [win,emit]
  by_cases u : i.toNat = Desk.stem Access.fixed s
  · rw [ite_eq_left u,ite_eq_left u]
    by_cases z : i.toNat = 0 <;> simp [oldBit,forward,z,marks,weave,visible,merge,mirror,Orders.act,w,a,g,
      screen,copyShown,absent,h,atSide,actBit,r]
  rw [ite_eq_right u,ite_eq_right u]
  by_cases z : i.toNat = 0 <;> simp [oldBit,forward,z,marks,weave,visible,merge,mirror,Orders.act,w,a,g,
    screen,copyShown,absent,h,atSide,actBit,r]

theorem inputs (h : seen false = true) (p : Plan) (s : Level) (i : ℤ) (k : ℕ) :
    pair b o seen (drive p s i k) =
      if k < endAge p s then emit s i (oldBit b i) else marks b.center.old.narrow := by
  unfold drive
  split
  · exact prime b o seen h p s i k
  exact quiet b o seen

end Draw

end
end Gacs.Paper.Uniform.Live.Systematic
