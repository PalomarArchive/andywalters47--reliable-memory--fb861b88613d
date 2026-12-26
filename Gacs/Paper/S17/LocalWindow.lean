module

public import Gacs.Paper.S17.TwoTimes

/-! G → F, §16.3. Extract actual error-free strips around the two conflicting sites whenever a wide attribution interval cannot be used. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

/-- The short spatial strip is a lower-damage test. It covers
the full §16.1 interval ending at the relevant actual stamp. -/
def deepPast (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (v : Time) :=
  ∀ z, 100*|z-x| ≤ 9*(s.next.B:ℤ) → ∀ t, t ≤ v+3*s.high → v < t+Gap15.attribSpan s →
    h z t ∉ L.L.bad

namespace Overlap
variable (e : Overlap r h)

/-- In the localized case the guarded core funds both strips
simultaneously. The old stamp can be a full lookback earlier
than the later one. -/
theorem deep (funds : Gap15.funded s) (core : e.directCore x a)
    (dry : Ten.clear L.L s.next.B s.next.high h x a false)
    {i j : ℕ} (left : i < s.Q) (right : j < s.Q)
    (near : |Nineteen.place s e.left i-Nineteen.place s e.other j| < (s.B:ℤ)) :
    deepPast s L h (Nineteen.place s e.left i) e.old ∧
    deepPast s L h (Nineteen.place s e.other j) e.later := by
  obtain ⟨side,_,beg,late⟩ := core
  have b : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  constructor
  · intro z space t before recent bad
    apply dry t (history_inside funds beg late e.recent (e.order.le.trans e.before) before recent)
    refine ⟨z,?_,bad⟩
    rcases side with rfl|rfl
    · exact protected_pitch left (by simpa using b) space
    exact protected_pitch right (by rw [abs_sub_comm]; exact near) space
  intro z space t before recent bad
  apply dry t (history_inside funds beg late
    (e.recent.trans (add_lt_add_left e.order _)) e.before before recent)
  refine ⟨z,?_,bad⟩
  rcases side with rfl|rfl
  · exact protected_pitch left near space
  exact protected_pitch right (by simpa using b) space

end Overlap

/-- One exact stamp at a protected lower position. -/
structure StampAt (r : Reader s L U) (h : History ℤ L.S) (x : ℤ)
    (v : Time) (i : ℕ) : Prop where
  date : candidate r h x v
  present : U.L.present (fromRow r h x v)
  inside : i < s.Q
  protectedHere : widePast s L h x v ∨ deepPast s L h (Nineteen.place s x i) v

/-- Only the one-position projection of the attribution estimate
is needed by handover. -/
def edgeCoverage (r : Reader s L U) (h : History ℤ L.S) :=
  ∀ x v i, StampAt r h x v i → supported s v (atIndex r h x i)

/-- At a protected conflict, §16.3 coverage of a single pair
forces a common date. Their residues contradict lower legality. -/
theorem Overlap.impossible (e : Overlap r h) (funds : Gap15.funded s)
    (d : Regular L.L.vacancy s.B h) (attribution : edgeCoverage r h) : False := by
  obtain ⟨i,l,j,q,near⟩ := crossing_pair e.apart e.distance
  have prep :
      (widePast s L h e.left e.old ∨ deepPast s L h (Nineteen.place s e.left i) e.old) ∧
      (widePast s L h e.other e.later ∨ deepPast s L h (Nineteen.place s e.other j) e.later) := by
    rcases e.alternative funds with ⟨a,b⟩ | ⟨z,t,core,dry⟩
    · exact ⟨Or.inl a,Or.inl b⟩
    have m := e.deep funds core dry l q near
    exact ⟨Or.inr m.1,Or.inr m.2⟩
  obtain ⟨t,p,m⟩ := shared_date
    (attribution _ _ _ ⟨e.earlierRow,e.read,l,prep.1⟩)
    (attribution _ _ _ ⟨e.otherRow,e.readOther,q,prep.2⟩)
    e.order.le (e.before.trans_lt e.recent)
  exact clash d e.apart near p m

/-- Sufficient reduction to §16.3 together with its localized
edge case. Neither physical assertion is assumed by regularity. -/
theorem handover_of_coverage (funds : Gap15.funded s)
    (d : Regular L.L.vacancy s.B h) (attribution : edgeCoverage r h) :
    handover r h := by
  intro x y xy close v t a l m b q q' i j k k' watch
  let e : Overlap r h := ⟨x,y,v,t,a,xy,close,l,m,b,q,q',i,j,k,k',watch⟩
  exact (e.impossible funds d attribution).elim

end
end Gacs.Paper.Frontier
