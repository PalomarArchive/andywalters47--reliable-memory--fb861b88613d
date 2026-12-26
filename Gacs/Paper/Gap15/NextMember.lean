module

public import Gacs.Paper.Gap15.Cutoff

/-! G, §§15.16–17. Match right neighbors through both regular and straddling work periods. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x y : Cell s}

/-- To the right of the center a sibling with next index
is farther from the center, even with a wrapped raw address.
Thus a cut at that bond forces the right cell to have full age. -/
theorem forwardCut (i : innerAddr s x.addr.val) (c : center s ≤ x.addr.val)
    (h : splitWork x y true) : y.age.val = s.U-1 := by
  obtain ⟨m,k⟩ := h
  rcases k with k|k
  · exact k.2.2
  have low := i.1
  have high := i.2
  have step : y.addr.val % s.Q = x.addr.val+1 := by
    change y.addr.val % s.Q = x.addr.val % s.Q + 1 at m
    rw [Int.emod_eq_of_lt low high] at m
    exact m
  have closer := k.1
  unfold ahead centerDist center at closer
  unfold center at c
  rw [abs_of_nonneg (sub_nonneg.mpr c),abs_lt] at closer
  by_cases l : innerAddr s y.addr.val
  · rw [Int.emod_eq_of_lt l.1 l.2] at step
    omega
  unfold innerAddr at l
  omega

/-- The only legal nongerm at an ordinary internal address
is a member. This converts the geometry to a kind test. -/
theorem forcedMember (g : Twelve.legal y.toHead) (l : y.kind.live)
    (u : innerAddr s y.addr.val) (ng : y.kind ≠ .germ) : y.kind = .member := by
  rcases cases_live l ng with m|⟨j,e⟩
  · exact m
  exact False.elim ((placed 0 _ g).2 j e ((inner_iff 0 _).2 u))

/-- Beyond the center, a sibling ahead inside the swept strip
must be an actual next member of the same colony. The age cap
rules out a shifted old germ or extension at a straddling cut. -/
theorem nextMember (i : innerAddr s x.addr.val) (c : center s ≤ x.addr.val)
    (j : x.addr.val+1 < s.Q) (m : x.kind = .member)
    (f : siblings x y true) (g : Twelve.legal y.toHead)
    (bound : y.age.val = s.U-1 → y.kind = .member) :
    y.kind = .member ∧ y.addr.val = x.addr.val+1 := by
  rcases f.2.2.1 with h|h
  · have a : y.addr.val = x.addr.val+1 := h.2.1
    have ng : y.kind ≠ .germ := by
      intro z
      have y₀ := h.2.2.1.mpr z
      rw [m] at y₀
      contradiction
    have u : innerAddr s y.addr.val := by rw [a]; exact ⟨by have := i.1; omega,j⟩
    exact ⟨forcedMember g f.2.1 u ng,a⟩
  have k := bound (forwardCut i c h)
  have r : innerAddr s y.addr.val := (inner_iff 0 _).1 ((placed 0 _ g).1 k)
  have a : y.addr.val % s.Q = x.addr.val % s.Q + 1 := h.1
  rw [Int.emod_eq_of_lt i.1 i.2,Int.emod_eq_of_lt r.1 r.2] at a
  exact ⟨k,a⟩

end
end Gacs.Paper.Gap15
