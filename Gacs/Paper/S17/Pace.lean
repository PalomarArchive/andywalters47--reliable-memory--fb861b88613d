module

public import Gacs.Paper.S17.Event

/-! Lemma 17.2(4) for §20, charged in actual lower-grid dates.
Fetch a predecessor and two consecutive service calls strictly
inside the repair interval. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {v w : Beam s} {x : ℤ} {i a N H t : ℕ}

/-- With four upper dwells there are three successive visits.
The first serves as the observed predecessor of the second. -/
theorem visits_three (r : IntervalChecks M h x a (↑(a+N:ℕ))) (d : discrete h)
    (q : M.P.upper = H) (m : t+4*H ≤ N) :
    ∃ u y z, t ≤ u ∧ z < t+4*H ∧ orderedVisits h x a u y ∧ orderedVisits h x a y z := by
  have s₀ := fun k (g : k+H ≤ N) => frequent r d q g
  obtain ⟨u,y,p,l,e,f,g,k⟩ := consecutive s₀ (by omega : t+2*H ≤ N)
  have zz : ∃ z, y < z ∧ z < t+4*H ∧ visit h x a z := by
    obtain ⟨w,b,j,r⟩ := s₀ (y+1) (by omega)
    exact ⟨w,b,by omega,r⟩
  obtain ⟨z,b,w⟩ := Nat.find_spec zz
  exact ⟨u,y,_,p,b,⟨f,l,g,k⟩,g,z,w,
    fun u i j o => j.not_ge (Nat.find_min' zz ⟨i,j.trans b,o⟩)⟩

structure Readout (s : Level) (v w : Beam s) (M : Rob S D)
    (h : History ℤ S) (a N : ℕ) where
  site : ℕ → ℤ
  columns : ∀ i, i < v.d → Column M h (site i) a N v w i

/-- The actual dwell tests and rule projections give all the paired
visits needed to absorb the read-to-write lags. -/
theorem cadence (r : Readout s v w M h a N) (q : M.P.upper = H) :
    pairedVisits v w (4*H) N := by
  intro t d i k
  let p := r.columns i k
  obtain ⟨u,y,z,f,l,m,n⟩ := visits_three p.run p.disc q d
  have e := n.2.1
  obtain ⟨b,_,j⟩ := sees p m (by omega)
  obtain ⟨c,g,w⟩ := sees p n (by omega)
  refine ⟨y,z,c,f.trans m.2.1.le,g.le,l,⟨b,j⟩,w,?_⟩
  intro i₀ j₀ k₀
  have a₀ := w.atMost
  have a₁ := own_hold p n (by omega) j₀ (by omega)
  have a₂ := own_hold p n (by omega) (show y < i₀+1 by omega) (by omega)
  rw [a₁.1,a₂.1]

/-- When a shoulder position has no physical switch on the row,
the entire observed letter is unchanged at that step. -/
theorem fixed (p : Column M h x a N v w i) (d : t < N)
    (q : ¬visit h x a t) : v.cell (t+1) i = v.cell t i := by
  rw [p.letters (t+1) d,p.letters t d.le,show a+(t+1) = a+t+1 by omega,no_visit p.disc q]

end
end Gacs.Paper.Seventeen
