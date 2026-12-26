module

public import Gacs.Paper.S17.Deadline
public import Gacs.Paper.S15.Before

/-! Lemmas 14.18 and 17.2 needed at §§15.16–17 and 20.
At a missing visible port, data from a latent or absent cell
do not give a time-consistent neighbour. The priority of 14.17
marks this exposure as in the text and (14.6), regardless of
the default vacant age. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
open Fifteen (Scene atCell Ground)
variable {s : Level} {S D : Type} {A : Scene s S D} {j : Bool} {w : Config ℤ S}
    {x : ℤ}

def blindPulse (u : Input (Marked s)) (j : Bool) :=
  exposed (rows u) j ∧ ¬u.adjacent j

def exposedPulse (u : Input (Marked s)) (p : Counter coolTime) :=
  if blindPulse u false then freshPulse false (ask u false)
  else if blindPulse u true then freshPulse true (ask u true)
  else emit u p

/-- All the previous propagation tests apply unchanged if
neither side is exposed to a missing visible port. -/
theorem exposed_other (u : Input (Marked s)) (p : Counter coolTime)
    (l : ∀ i, ¬blindPulse u i) : exposedPulse u p = emit u p := by
  simp [exposedPulse,l]

/-- A nonterminal member with a missing or hidden neighbour
receives a nonzero mark, including when both sides are absent. -/
theorem exposure_sets (u : Input (Marked s)) (p : Counter coolTime)
    (m : u.center.kind = .member) (e : ¬endCell j u.center.toHead) (l : ¬u.adjacent j) :
    (exposedPulse u p).pin.val ≠ 0 := by
  have y : blindPulse u j := ⟨(member_exposed (rows u) j m).mpr ⟨fun k => l k.1,e⟩,l⟩
  cases j
  · simp [exposedPulse,y,freshPulse,mark,sign]
  unfold exposedPulse
  split
  · simp [freshPulse,mark,sign]
  simp [freshPulse,mark,sign]

/-- Even a signed Heal-sync command must read the missing
port, so it cannot advance at this exposed site. -/
theorem missing_sync (u : Input (Marked s)) (d : Bool → Depth) (m : ¬u.adjacent j) :
    ¬moves u d := by
  rintro ⟨_,_,_,_,a,_⟩
  exact m (a j).1

def localMarked (A : Scene s S D) (k : S → Bool) (w : Config ℤ S) (x : ℤ) :
    Input (Marked s) :=
  let y := view A.M.L A.F A.M.B w x
  ⟨⟨y.center.toCell,k (w x)⟩,fun i => ⟨(y.side i).toCell,
    k ((ports A.M.L (Ten.neighborhood A.M.L A.M.B w x)).side i)⟩,y.adjacent⟩

def sameCore (x y : Cell s) :=
  y.kind = x.kind ∧ y.addr = x.addr ∧ y.color = x.color ∧ y.age = x.age

/-- Only head fields relevant to the parent need to be held. -/
theorem hold_core (x : Cell s) : sameCore x x := ⟨rfl,rfl,rfl,rfl⟩

/-- The continued identity of the parent composes on these
fields even as physical marking and death timers change. -/
theorem core_next {x y z : Cell s} (h : sameCore x y) (g : sameCore y z) : sameCore x z :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,g.2.2.2.trans h.2.2.2⟩

structure MemberUpdates (A : Scene s S D) (k : S → Bool) : Prop where
  assign : ∀ (w : Config ℤ S) x z,
    Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w x) z →
    (A.F (w x)).kind = .member → (A.F z).kind.live →
    let i := localMarked A k w x
    ∃ p h, (A.F z).frozen = (propped h (exposedPulse i p)).pin ∧
      ((A.F (w x)).frozen.val ≠ 0 →
        (∃ d, moves i d) ∨ sameCore (A.F (w x)).toCell (A.F z).toCell)

/-- A donor with a missing facing neighbour and a prior
nonzero mark keeps its member address, age and color at an
actual switch if it survives that switch. -/
theorem marked_donor {z : S} {k : S → Bool} (p : MemberUpdates A k)
    (q : Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w x) z)
    (m : (A.F (w x)).kind = .member) (live : (A.F z).kind.live)
    (e : ¬endCell j (A.F (w x)).toHead)
    (f : ¬seenLetter A.M.L (w (Ten.shift x j A.M.B))) :
    (A.F z).frozen.val ≠ 0 ∧
    ((A.F (w x)).frozen.val ≠ 0 → sameCore (A.F (w x)).toCell (A.F z).toCell) := by
  obtain ⟨i,_,r,d⟩ := p.assign w x z q m live
  have y : ¬(localMarked A k w x).adjacent j :=
    fun b => f (location A.M.L A.F (w := w) (x := x) (B := A.M.B) b).2.1
  exact ⟨by rw [r]; exact propped_pin _ (exposure_sets _ _ m e y),
    fun l => (d l).resolve_left (fun ⟨d,u⟩ => missing_sync _ d y u)⟩

end
end Gacs.Paper.Seventeen
