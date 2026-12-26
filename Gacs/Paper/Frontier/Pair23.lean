module

public import Gacs.Paper.Frontier.Straight23
public import Gacs.Paper.Frontier.WorkBandHistory

/-! §18. The route of the real task when the two colonies touch. Two colonies standing exactly
one colony apart, each full of members throughout, tested and not yet in Process, are an active
route from the far colony into the near one. Nothing is asked about mail, racks or the past. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Road23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Rack23 Rail23
open WorkBand.Loading
set_option maxRecDepth 4600
set_option maxHeartbeats 800000
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

/-- A member of a full colony carries its own place. -/
theorem placed {o : ℤ} {t : Time} {i : ℕ} (row : Nineteen.cohort j.r j.h o t) (on : i < j.s.Q) :
    (j.cell (j.h (point j o i) t)).2.kind = .member ∧
      (j.cell (j.h (point j o i) t)).2.core.val.addr.val = i := by
  let z := headAt j.r j.h ⟨point j o i,t⟩
  have kind : z.kind = .member := (row.2 _ on).2
  have law : Twelve.legal z.toHead := j.legal_read _ _
  have fit : innerAddr j.s z.addr := by simpa only [Twelve.legal,kind] using law
  exact ⟨kind,(Int.emod_eq_of_lt fit.1 fit.2).symm.trans (row.1.2 i on)⟩

/-- The line through two touching colonies, travelling in direction `k` out of the colony at `o`. -/
def twin (s : Level) (k : Bool) (o : ℤ) : Way where
  n := 2*s.Q
  k := k
  active := true
  seam := s.Q
  touch := true
  site := fun i => (if k then o else o+((s.Q:ℤ)-1)*(s.B:ℤ)) + dir k * ((i:ℤ) * (s.B:ℤ))

/-- The colony the line lands in. -/
def landing (s : Level) (k : Bool) (o : ℤ) : ℤ := o + dir k * ((s.Q:ℤ) * (s.B:ℤ))

theorem twin_site {k : Bool} {o : ℤ} {i : ℕ} (on : i < 2*j.s.Q) :
    (twin j.s k o).site i =
      if i < j.s.Q then point j o (if k then i else j.s.Q-1-i)
      else point j (landing j.s k o) (if k then i-j.s.Q else 2*j.s.Q-1-i) := by
  unfold twin landing point Nineteen.place dir
  cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> split
  · rw [show ((j.s.Q-1-i : ℕ):ℤ) = (j.s.Q:ℤ)-1-i by omega]; ring
  · rw [show ((2*j.s.Q-1-i : ℕ):ℤ) = 2*(j.s.Q:ℤ)-1-i by omega]; ring
  · ring
  · rw [show ((i-j.s.Q : ℕ):ℤ) = (i:ℤ)-j.s.Q by omega]; ring

/-- §18. Two touching full colonies of one color are an active route. -/
theorem touching (k : Bool) (o : ℤ) {lo hi : Time}
    (send : ∀ t ∈ Set.Icc lo hi, Nineteen.cohort j.r j.h o t)
    (land : ∀ t ∈ Set.Icc lo hi, Nineteen.cohort j.r j.h (landing j.s k o) t)
    (tests : ∀ i < 2*j.s.Q, ∀ t ∈ Set.Icc lo hi, guard j.M j.h ((twin j.s k o).site i) t true)
    (young : ∀ i < 2*j.s.Q, ∀ t ∈ Set.Icc lo hi, ageAt j ((twin j.s k o).site i) t < j.s.process)
    (ink : ∀ i, i+1 < 2*j.s.Q → ∀ t ∈ Set.Icc lo hi,
      (j.A.F (j.h ((twin j.s k o).site i) t)).color = (j.A.F (j.h ((twin j.s k o).site (i+1)) t)).color) :
    Route a j (twin j.s k o) lo hi := by
  have q : 0 < j.s.Q := by have := (stages j.s).1; omega
  have at' : ∀ i < 2*j.s.Q, ∀ t ∈ Set.Icc lo hi,
      (j.cell (j.h ((twin j.s k o).site i) t)).2.kind = .member ∧
      ((j.cell (j.h ((twin j.s k o).site i) t)).2.core.val.addr.val:ℤ) =
        Mail.place j.s k ((twin j.s k o).loc j.s i) := by
    intro i on t dt
    have key : ∀ (x p : ℤ) (m : ℕ), x = point j p m → Nineteen.cohort j.r j.h p t → m < j.s.Q →
        (j.cell (j.h x t)).2.kind = .member ∧ (j.cell (j.h x t)).2.core.val.addr.val = m := by
      intro x p m e row on
      subst e
      exact placed a j row on
    have e := twin_site a j on (k:=k) (o:=o)
    have lc : (twin j.s k o).loc j.s i = if i < j.s.Q then (i:ℤ) else (i:ℤ)-j.s.Q := by
      unfold Way.loc
      change (if i < j.s.Q then (i:ℤ) else (i:ℤ)-(((2*j.s.Q : ℕ):ℤ)-j.s.Q)) = _
      split
      · rfl
      · push_cast; ring
    rw [lc]
    unfold Mail.place
    by_cases h : i < j.s.Q
    · simp only [h,↓reduceIte] at e ⊢
      have p := key _ _ _ e (send t dt) (by split <;> omega)
      refine ⟨p.1,?_⟩
      rw [p.2]
      cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true]
      omega
    · simp only [h,↓reduceIte] at e ⊢
      have p := key _ _ _ e (land t dt) (by split <;> omega)
      refine ⟨p.1,?_⟩
      rw [p.2]
      cases k <;> simp only [ite_true,ite_false,Bool.false_eq_true]
      all_goals omega
  refine straight a j (twin j.s k o) (if k then o else o+((j.s.Q:ℤ)-1)*(j.s.B:ℤ)) ?_ (fun _ => rfl) (fun _ => rfl)
    ?_ tests young (fun i on t dt => (at' i on t dt).2) ?_ ink (fun h => Bool.noConfusion h)
  · refine ⟨?_,?_,fun _ => Or.inl rfl,fun _ _ => rfl⟩
    · change j.s.Q ≤ 2*j.s.Q ∧ 2*j.s.Q ≤ 3*j.s.Q; omega
    · change if true = true then j.s.Q ≤ j.s.Q ∧ j.s.Q ≤ 2*j.s.Q-j.s.Q else _
      simp only [↓reduceIte]; omega
  · intro i on t dt
    rw [show (j.A.F (j.h ((twin j.s k o).site i) t)).kind = .member from (at' i on t dt).1]
    trivial
  · intro i on t dt
    refine ⟨fun _ => ?_,fun _ => (at' i on t dt).1⟩
    change (true = true ∧ i < j.s.Q) ∨ 2*j.s.Q-j.s.Q ≤ i
    by_cases h : i < j.s.Q
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr (by omega)

#print axioms touching
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Road23
