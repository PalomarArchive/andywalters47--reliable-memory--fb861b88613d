module

public import Gacs.Paper.Gap15.AreaOpening

/-! G → 15.16. Start at an exposed member on a real lower history. A nonempty weak interval follows by right continuity; continuation up to an exit is separate. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- The base at which the leftward join is queried. For a
right-facing edge this is the next site. -/
def faceSite (A : Scene s S D) (x : ℤ) (j : Bool) :=
  if j then x+A.M.B else x

def collar (s : Level) : ℤ := ((radius+healSpan+10:ℕ):ℤ)*s.B

/-- Inputs of the §15.16 evolution at the initial exposure.
Time, orientation and the actual origin are explicit. -/
structure WeakStart (A : Scene s S D) (o x : ℤ) (t : Time) (j : Bool) : Prop where
  member : belonging A o x t
  inside : innerAddr s (addrAt A ⟨x,t⟩)
  base : o ≤ x
  loose : ¬endCell j (atCell A ⟨x,t⟩).toHead
  openFace : ¬Gap15.joined A (faceSite A x j) t
  prior : 2*A.M.P.upper ≤ t
  clear : clearArea A (x-collar s) (x+collar s) t (t+splitDuration s)

/-- The backward inference in §15.17 searches for the lasting
weak slit. Both directions of that search have their actual
guard areas, with two upper dwells for past observations. -/
structure CoveredStart (A : Scene s S D) (o x : ℤ) (t : Time) (j : Bool) : Prop
    extends WeakStart A o x t j where
  past : 2*A.M.P.upper+splitDuration s ≤ t
  around : clearArea A (x-collar s) (x+collar s)
    (t-splitDuration s) (t+splitDuration s)

variable {j : Bool}

/-- Unjoined in spatial order is the physical lack of a
sibling on that side, including an absent or displaced neighbor. -/
theorem joined_iff :
    Gap15.joined A (faceSite A x j) t ↔
      siblings (atCell A ⟨x,t⟩) (atCell A ⟨Gap15.near A x j,t⟩) j := by
  cases j
  · exact ⟨fun k => swap _ _ true k,fun k => swap _ _ false k⟩
  simp [Gap15.joined,faceSite,Gap15.near,Ten.shift]

/-- Start an actual segment of the weak edge. No claim that
the meeting remains weak after either participant changes. -/
theorem WeakStart.segment (e : WeakStart A o x t j) (r : rightConstant A.h) :
    ∃ b, t < b ∧ ∀ v ∈ Set.Icc t b, belonging A o x v ∧
      ¬strongLeft A (faceSite A x j) v ∧ ¬Gap15.joined A (faceSite A x j) v := by
  obtain ⟨u,g,h⟩ := r x t
  obtain ⟨w,m,n⟩ := r (Gap15.near A x j) t
  obtain ⟨b,b₀,b₁⟩ := exists_between (lt_min g m)
  refine ⟨b,b₀,?_⟩
  intro v q
  have left := h v q.1 (q.2.trans_lt (b₁.trans_le (min_le_left _ _)))
  have right := n v q.1 (q.2.trans_lt (b₁.trans_le (min_le_right _ _)))
  have old : belonging A o x v := by
    simp only [belonging,baseAt,atCell,left]
    exact e.member
  have gap : ¬Gap15.joined A (faceSite A x j) v := by
    rw [joined_iff]
    simp only [atCell,left,right]
    exact mt joined_iff.mpr e.openFace
  exact ⟨old,fun ⟨_,p,w,_⟩ => gap (w _ ⟨p,le_rfl⟩),gap⟩

end
end Gacs.Paper.Seventeen.Locus
