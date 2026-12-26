module

public import Gacs.Paper.S17.Relight.BandGoal

/-! §17.2. The donor check for RecoveryWindow.BandGoal under the combined split rule. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near viewed)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {a u v d t b : Time}
    {f : Gap15.Fields A} {j : Bool} {q : ℕ}

/-- A legally placed live younger sibling across Finish from a
member is a member. At the split its raw address is closer to
the center, hence inside the body. The split test excludes
a newly created germ. No assumption on the old lip age is used. -/
theorem fresh_peer {z y : Cell s}
    (lz : Twelve.legal z.toHead) (ly : Twelve.legal y.toHead)
    (m : z.kind = .member) (live : y.kind.live)
    (step : splitWork z y j) (closer : Thirteen.ahead y z) (cut : cutPair y z) :
    y.kind = .member := by
  have near := (inner_iff 0 _).mp ((placed 0 _ lz).1 m)
  have inside : innerAddr s y.addr.val := by
    unfold innerAddr at near ⊢
    unfold Thirteen.ahead centerDist center at closer
    rw [abs_lt] at closer
    rcases le_total 0 (z.addr.val - (s.Q:ℤ)/2) with h|h
    · rw [abs_of_nonneg h] at closer
      omega
    rw [abs_of_nonpos h] at closer
    omega
  rcases Gap15.cases_live live (fun g => step.second ⟨g,m,cut⟩) with done|⟨side,arm⟩
  · exact done
  exact False.elim ((placed 0 _ ly).2 side arm ((inner_iff 0 _).mpr inside))

/-- The service reader obtains a real member whenever it sees a
sibling at the next pitch after clearance. The younger edge uses
fresh_peer. The other two edges use youth and legal placement. -/
theorem actual_peer (r : FrontTests A x d t) (a : Ground A) (p : Gap15.Table A)
    (l : d ≤ b) (e : b ≤ t) (z : young A x d t)
    (m : member A (near A x j) b) (k : ¬endCell (!j) (A.F (A.h (near A x j) b)).toHead)
    (u : siblings (atCell A ⟨near A x j,b⟩) (atCell A ⟨x,b⟩) (!j)) :
    member A x b := by
  have left := r.legal a p (Or.inr ⟨j,rfl⟩) l e u.1
  have right := r.legal a p (Or.inl rfl) l e u.2.1
  rcases u.2.2.1 with h|h
  · exact inside_peer left right m k h u.2.1
  rcases h.crossing with ⟨_,_,old⟩|⟨closer,cut⟩
  · exact Classical.byContradiction fun absent => (z b l e absent u.2.1).ne old
  exact fresh_peer left right m u.2.1 h closer cut

end
end Gacs.Paper.Seventeen
