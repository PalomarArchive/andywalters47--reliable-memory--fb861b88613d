module

public import Gacs.Paper.S10.Damage

/-! Deterministic step in Lemma 10.5 with the window correction
of #3918 and #4039. We must allow nonclosed sets of real times.
A one-period margin avoids requiring the infimum to be attained
for the half-open temporal interval. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Restore (near slab margin)

def tight (s : Size) (p q : Point) :=
  near (9*(s.B:ℤ)+2*((s.B:ℤ)/2)-(s.B:ℤ)/2) p.1 q.1 ∧ within (14*s.T) p.2 q.2

def inspect (s t : Size) (p q : Point) :=
  near (grip t.B+15*s.B) p.1 q.1 ∧ within (5*t.T+15*s.T) p.2 q.2

variable {s t : Size} {D A E : Marks} {p q : Point}

/-- A nonempty damage set with every pair tight fits in a
single translate of the original βV. No temporal endpoints need
to occur among the marks. -/
theorem fit (a : p ∈ A) (h : ∀ u ∈ A, ∀ v ∈ A, tight s u v) : enclosed s A := by
  let X := Prod.fst '' A
  let Y := Prod.snd '' A
  have nx : X.Nonempty := ⟨_,p,a,rfl⟩
  have ny : Y.Nonempty := ⟨_,p,a,rfl⟩
  have bx : BddBelow X := by
    refine ⟨p.1 - 15*s.B,?_⟩
    rintro _ ⟨u,b,rfl⟩
    have l := (h p a u b).1.1
    omega
  have by' : BddBelow Y := by
    refine ⟨p.2 - 14*s.T,?_⟩
    rintro _ ⟨u,b,rfl⟩
    linarith [(h p a u b).2.1]
  obtain ⟨m,d,x⟩ := Int.csInf_mem nx bx
  refine ⟨(sInf X,sInf Y),?_⟩
  intro u hu
  have k : u.2 - 14*s.T ≤ sInf Y := by
    apply le_csInf ny
    rintro _ ⟨v,hv,rfl⟩
    linarith [(h u hu v hv).2.1]
  simp only [scaled,Set.mem_ofPred_eq,Nat.cast_ofNat]
  refine ⟨⟨csInf_le bx ⟨u,hu,rfl⟩,?_⟩,csInf_le by' ⟨u,hu,rfl⟩,?_⟩
  · have l := (h u hu m d).1.1
    omega
  · linarith [s.period]

/-- The inspection area around any point includes the point. -/
theorem inspect_self (s t : Size) (p : Point) : inspect s t p p := by
  have := s.space
  have := t.space
  exact ⟨by unfold near grip; omega,by unfold within; constructor <;> linarith [t.period,s.period]⟩

/-- From an island member one more upper-scale link still
lies inside the inspection area. -/
theorem inspect_next {u : Point} (a : near (15*s.B) p.1 u.1)
    (b : within (15*s.T) p.2 u.2) (e : link t u q) : inspect s t p q := by
  obtain ⟨g,z⟩ := e
  refine ⟨by unfold near at *; omega,?_⟩
  unfold within at *
  constructor <;> linarith

/-- A survivor has two nearby marks whose grid supports
can be separated. Otherwise the inspected marks themselves
form a deletable island. -/
theorem two_points (h : p ∈ lift s t D) :
    ∃ u ∈ D, ∃ v ∈ D, inspect s t p u ∧ inspect s t p v ∧ ¬tight s u v := by
  let A := {u | u ∈ D ∧ inspect s t p u}
  have a : p ∈ A := ⟨h.1,inspect_self _ _ _⟩
  by_contra! no
  have sm : ∀ u ∈ A, ∀ v ∈ A, tight s u v := fun u hu v hv =>
    no u hu.1 v hv.1 hu.2 hv.2
  have f := fit a sm
  apply h.2 A _ a
  refine ⟨fun _ m => m.1,⟨f,fun x hx y hy => (sm x hx y hy).1⟩,(far_iff ..).mpr ?_⟩
  intro u hu v hv l
  have e := sm p a u hu
  refine ⟨hv,inspect_next ?_ ?_ l⟩
  · have r := e.1
    unfold near at *
    omega
  obtain ⟨y,z⟩ := e.2
  unfold within
  constructor <;> linarith [s.period]

/-- Locality of the exact island deletion. A second mark
set that agrees in the inspection area has all the same
deletable islands containing the central point. -/
theorem same_island (eq : ∀ z, inspect s t p z → (z ∈ D ↔ z ∈ E))
    (h : Island s t D A) (a : p ∈ A) : Island s t E A := by
  have around (u) (hu : u ∈ A) (v) (l : link t u v) : inspect s t p v :=
    inspect_next (close_bounds (island_close h a hu)).1
      (close_bounds (island_close h a hu)).2 l
  refine ⟨?_,h.2.1,(far_iff ..).mpr ?_⟩
  · intro u hu
    have self : link t u u := by
      have := t.space
      exact ⟨by unfold near grip; omega,by unfold within; constructor <;> linarith [t.period]⟩
    exact (eq _ (around _ hu _ self)).mp (h.1 hu)
  · intro u hu v hv l
    exact (far_iff ..).mp h.2.2 _ hu _ ((eq _ (around _ hu _ l)).mpr hv) l

/-- Membership in the next damage set is determined by
the fixed inspection area, without reference to the rest of
the possibly infinite history. -/
theorem local_lift (eq : ∀ z, inspect s t p z → (z ∈ D ↔ z ∈ E)) :
    p ∈ lift s t D ↔ p ∈ lift s t E := by
  have h := eq _ (inspect_self _ _ _)
  have back := fun z l => (eq z l).symm
  exact ⟨fun m => ⟨h.mp m.1,fun A i a => m.2 A (same_island back i a) a⟩,
    fun m => ⟨h.mpr m.1,fun A i a => m.2 A (same_island eq i a) a⟩⟩

end
end Gacs.Paper.Ten
