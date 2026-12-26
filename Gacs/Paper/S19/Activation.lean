module

public import Gacs.Paper.S19.Continuity

/-! §19.5 → §20.3. A settled young row following entry or a split creates an actual packet at the first eligible call. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S) (x : ℤ)

variable {r h x} {z v t : Time} {M : Ten.Rob L.S L.D}

/-- A clearing time and one more dwell of settled youth, together with
a recent entry or old stamp, suffice. The chosen payload date
and latest structural stamp need not be the same. -/
theorem activated (d : discrete h) (reg : Regular L.L.vacancy s.B h)
    (same : M.L = L.L) (width : M.B = s.B) (large : M.P.upper = s.high)
    (pass : Fourteen.passed M h)
    (start : candidate r h x z) (gate : anchor r h x z)
    (time : z+s.high ≤ t) (bound : t ≤ z+s.next.high)
    (row : ∀ b ∈ Set.Icc z t, cohort r h x b)
    (ready : ∀ b ∈ Set.Icc z t, reserve s L h x b)
    (young : ∀ w, w ≤ t → t ≤ w+(settleSpan s+s.high) → members r h x w ∧ lowRow r h x w) :
    ∃ c v, z ≤ c ∧ currentWord r h x c v ∧ last r h x v t ∧
      t < v+s.high ∧ proposal r h x t =
        if marked s L h x t then r.tracks.fault else content r.tracks (block s L h x c) := by
  have on := (show z ≤ t from le_self_add.trans time)
  obtain ⟨w,k,l,o⟩ := (row t ⟨on,le_rfl⟩).latest reg same width large pass (ready _ ⟨on,le_rfl⟩)
  obtain ⟨i,rfl⟩ := grid_candidate r h x d o
  have link := cohort.link start reg same width large pass row ready
  obtain ⟨b,_,bt,lo,some⟩ := link t ⟨on,le_rfl⟩
  obtain ⟨j,rfl⟩ := grid_candidate r h x d some
  have q : (choices r h x ⌊t⌋₊).Nonempty := ⟨j,(in_choices ..).mpr ⟨bt,lo,some⟩⟩
  let v := ((choices r h x ⌊t⌋₊).max' q:Time)
  have pick : last r h x v t := latest r h x d t q
  have iv : (i:Time) ≤ v := le_of_not_gt (fun a => pick.2.2.2 _ a k o)
  have close := l.trans_le (add_le_add_left iv _)
  have zv : z ≤ v := (lt_of_add_lt_add_right (time.trans_lt close)).le
  have fit : patient r h x v := by
    intro y a e
    exact young y (a.trans pick.1)
      ((close.le.trans (add_le_add_left e _)).trans_eq (by ring))
  have trimmed : linkedDates r h x z v := fun w f => link w ⟨f.1,f.2.trans pick.1⟩
  obtain ⟨c,ct,word⟩ := captured_since d start gate trimmed zv pick.2.2.1 fit le_rfl
    (pick.1.trans bound)
  refine ⟨c,v,ct,word,pick,close,?_⟩
  by_cases m : marked s L h x t
  · rw [proposal,ite_eq_left m,ite_eq_left m]
  rw [ite_eq_right m,proposed_at_last r h d pick m]
  exact retained_at d word

end
end Gacs.Paper.Nineteen
