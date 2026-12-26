module

public import Gacs.Paper.S17.FenceDepth

/-! §17.2. Crossing a measured depth link keeps the exceptional young cut of two nonmembers explicit. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed producedAt)
variable {j : Bool} {n : ℕ} {o : ℤ} {u : Time} {I : Set ℤ}

/-- The exceptional read relevant to this scan. Only an alien
older nonmember at its last age facing a younger nonmember can
need extra evidence. Ordinary members cannot make this read. -/
def cleanCuts (A : Scene s S D) (I : Set ℤ) (o : ℤ) (a b : Time) :=
  ∀ x ∈ I, ∀ u ∈ Set.Icc a b, ∀ j,
    stray A o x u → (atCell A ⟨x,u⟩).kind ≠ .member →
    ¬endCell j (atCell A ⟨x,u⟩).toHead →
    siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x j,u⟩) j →
    cutPair (atCell A ⟨near A x j,u⟩) (atCell A ⟨x,u⟩) →
    (atCell A ⟨near A x j,u⟩).kind = .member

namespace Scan
variable (w : Scan f I a b)
include w

/-- Each real held letter read in a tested column has a
legal stored head, even if its input was damaged. -/
theorem head_ok (c : viewed A x u) (h : A.M.P.upper ≤ u)
    (m : (atCell A ⟨x,u⟩).kind.live) :
    Twelve.legal (atCell A ⟨x,u⟩).toHead := by
  obtain ⟨_,_,_,y⟩ := Gap15.recent_input w.ground c m h
  exact w.work.table.place _ _ y m

/-- The older member case of the crossing guard comes from
the sibling test. The separate premise applies only at a
nonmember-to-nonmember cut, and only before this read. -/
theorem next_old (loc : x ∈ I) (bound : a+A.M.P.upper ≤ u) (last : u ≤ b)
    (str : stray A o x u) (old : durable (atCell A ⟨x,u⟩) n)
    (viewed' : viewed A (near A x j) u)
    (kin : siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x j,u⟩) j)
    (e : ¬endCell j (atCell A ⟨x,u⟩).toHead)
    (guard : cleanCuts A I o a b) :
    durable (atCell A ⟨near A x j,u⟩) (n+1) := by
  have h := w.head_ok (w.surveyed loc bound last) (le_add_self.trans bound) kin.1
  have k := w.head_ok viewed' (le_add_self.trans bound) kin.2.1
  refine (ancient_peer h k old e kin ?_).2
  intro turn
  by_cases m : (atCell A ⟨x,u⟩).kind = .member
  · have inner := (inner_iff 0 _).mp ((placed 0 _ h).1 m)
    rcases kin.2.2.1 with same|pair
    · exact inside_peer h k m e same kin.2.1
    rcases pair.crossing with ⟨_,lastAge⟩|⟨ahead',_⟩
    · have := w.room
      unfold cutPair at turn lastAge
      unfold Level.U at lastAge
      omega
    exact Gap15.forcedMember k kin.2.1 (Locus.inner_of_ahead inner ahead')
      (fun g => pair.second ⟨g,m,turn⟩)
  exact guard x loc u ⟨le_self_add.trans bound,last⟩ j str m e kin turn
end Scan

end
end Gacs.Paper.Seventeen
