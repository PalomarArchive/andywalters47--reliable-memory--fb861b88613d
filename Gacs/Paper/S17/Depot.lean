module

public import Gacs.Paper.S17.Pace

/-! Lemma 17.2(4) into §20. Eliminate the paired-visit and
marked-shoulder hypotheses via the underlying media. The first
partly observed switch retains an explicit condition. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {v w : Beam s} {x : ℤ} {i a N H t : ℕ}

def primed (_p : Column M h x a N v w i) (t : ℕ) :=
  visit h x a t → (∀ u, u < t → ¬visit h x a u) →
    (v.cell (t+1) i).age = (v.cell t i).age ∨ actual v w t i

/-- After the possibly partial first read the previous switch is
in the repair interval and the full observation proof applies. -/
theorem accounted (p : Column M h x a N v w i) (y : t < N)
    (k : primed p t) : (v.cell (t+1) i).age = (v.cell t i).age ∨ actual v w t i := by
  by_cases g : visit h x a t
  · by_cases e : ∃ u, u < t ∧ visit h x a u
    · let J := (Finset.range t).filter (visit h x a)
      have m : J.Nonempty := by
        obtain ⟨u,b,i⟩ := e
        exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,i⟩⟩
      have c := Finset.mem_filter.mp (J.max'_mem m)
      have d : orderedVisits h x a (J.max' m) t :=
        ⟨c.2,Finset.mem_range.mp c.1,g,fun u i b p =>
          i.not_ge (J.le_max' u (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,p⟩))⟩
      obtain ⟨u,_,h⟩ := sees p d y
      exact Or.inr ⟨u,h⟩
    exact k g (fun u m n => e ⟨_,m,n⟩)
  exact Or.inl (congrArg (fun x => x.age) (fixed p y g))

structure AtTick (v w : Beam s) (M : Rob S D) (h : History ℤ S) (a t : ℕ) where
  reader : Readout s v w M h a (t+1)
  first : ∀ i (g : i < v.d), primed (reader.columns i g) t
  markStart : Time
  front : Patch s M h v.toward v.rise markStart (↑(a+t:ℕ))
  calm : Front front v.d
  enough : markStart+2772*M.P.upper ≤ ↑(a+t:ℕ)
  receipt : ∀ i, i ≤ v.d → v.cell t i = front.f.value (h (front.place i) (↑(a+t:ℕ)))
  face : contact v w t
  same : ∀ i, i ≤ v.d → (v.cell (t+1) i).addr = (v.cell t i).addr
  hold : (v.cell (t+1) v.d).age = (v.cell t v.d).age

/-- A settled run of physical Freeze and the actual observations at
the next row determine every premise of a lagged local update. -/
theorem records (p : AtTick v w M h a t) : LagCall v w t :=
  ⟨p.face,marks_read (S := S) (D := D)
    ⟨M,h,p.markStart,_,p.front,p.calm,p.enough,p.receipt⟩,
    p.same,p.hold,fun i k => accounted (p.reader.columns i k) (Nat.lt_succ_self _) (p.first _ k)⟩

end
end Gacs.Paper.Seventeen
