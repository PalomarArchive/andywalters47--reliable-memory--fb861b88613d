module

public import Gacs.Paper.S19.CoveredDates
public import Gacs.Paper.S04.Configuration

/-! Consumer F, Definition 19.5 used in
20.2. Selection precedes error testing.
Damage has priority and yields the chosen
upper vacant damage letter. This is one
history map for all perturbation tables. -/

@[expose] public section

namespace Gacs.Paper.Nineteen

open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S)

/-- The latest full member stamp and the installed packet date are
distinct. Finite lookback delays visibility only on the old side of
a command. No physical information is assigned from a future input. -/
def fromRow (x : ℤ) (v : Time) := retained r h x v

/-- The existing structural clock remains independent of acceptance.
A successful observation supplies a real accepted packet. -/
def storedAt (x : ℤ) (v : Time) :=
  ∃ z, currentWord r h x z v ∧ accepted r.tracks (block s L h x z)

theorem picked {x : ℤ} {v : Time} (d : discrete h) (e : A.L.present (fromRow r h x v)) :
    storedAt r h x v := by
  obtain ⟨z,q,good,_⟩ := retained_present d e
  exact ⟨z,q,good⟩

theorem raw_at {x : ℤ} {v : Time} (d : discrete h) (c : captures r h x v) :
    fromRow r h x v = content r.tracks (block s L h x v) :=
  retained_at d c.self

theorem held_clean (x : ℤ) (v : Time) :
    fromRow r h x v ∉ A.L.bad := by
  unfold fromRow retained
  split
  · exact content_clean r.tracks _
  exact r.tracks.vacancy

def proposal (x : ℤ) (t : Time) :=
  if marked s L h x t then r.tracks.fault
  else if p : (choices r h x ⌊t⌋₊).Nonempty then
    fromRow r h x ((choices r h x ⌊t⌋₊).max' p)
  else A.L.vacancy.vac

/-- Complete the history read by the conflict test in Definition 4.16.
Only occupied proposals can be deleted. Marked letters are vacant. -/
def decoded (x : ℤ) (t : Time) :=
  filterConflicts A.L.vacancy s.next.B (atTime (proposal r h) t) x

def unobstructed (x : ℤ) (t : Time) :=
  A.L.present (proposal r h x t) →
    ¬conflict A.L.vacancy s.next.B (atTime (proposal r h) t) x

/-- A vacant or uncontested proposal passes the final check. -/
theorem retain {x : ℤ} {t : Time} (k : unobstructed r h x t) :
    decoded r h x t = proposal r h x t := by
  exact ite_eq_right fun e => k e.1 e.2

/-- Observed occupancy certifies successful conflict testing. -/
theorem alone {x : ℤ} {t : Time} (k : A.L.present (decoded r h x t)) :
    unobstructed r h x t := fun _ => (survives k).2

/-- Before conflicts the history rule preserves exactly the damage marker. -/
theorem proposal_marked (x : ℤ) (t : Time) :
    proposal r h x t ∈ A.L.bad ↔ marked s L h x t := by
  unfold proposal
  split
  · rename_i k
    exact iff_of_true r.tracks.damaged k
  · rename_i k
    split
    · exact iff_of_false (held_clean r h x _) k
    · exact iff_of_false r.tracks.vacancy k

/-- Decoding does not introduce any
new damage or hide a surviving mark. -/
theorem marked_iff (x : ℤ) (t : Time) :
    decoded r h x t ∈ A.L.bad ↔ marked s L h x t := by
  rw [← proposal_marked]
  by_cases z : proposal r h x t ∈ A.L.bad
  · rw [retain r h (fun on => (on (A.L.holes z)).elim)]
  refine iff_of_false ?_ z
  unfold decoded filterConflicts
  split
  · exact r.tracks.vacancy
  exact z

/-- The decoded damage set is exactly
the startup observer applied to the
actual lower damage set. A retained fault
letter survives conflict filtering. -/
theorem damage_eq : Ten.damage A.L.bad (decoded r h) = bigDamage s L h := by
  ext p
  constructor
  · rintro ⟨x,t,rfl,e⟩
    exact (marked_iff r h x t).mp e
  · intro e
    obtain ⟨x,t,rfl,_⟩ := e.1
    exact (Ten.damage_iff ..).mpr ((marked_iff r h x t).mpr e)

/-- All decoded histories of discrete
inputs are held between integer dates.
This covers both the moving cutoff and
the upper damage override. -/
theorem decoded_grid (g : discrete h) : discrete (decoded r h) := by
  intro x t
  have same : atTime (proposal r h) t = atTime (proposal r h) ⌊t⌋₊ := by
    funext y
    change proposal r h y t = proposal r h y _
    simp only [proposal,marker s L h g y t,Nat.floor_natCast]
  unfold decoded
  rw [same]

/-- Every occupied proposed site has
the exact latest candidate required in
the legality proof, and passes all the
packet and utility checks at its captured date. -/
theorem proposal_actual (g : discrete h) {x : ℤ} {t : Time} (e : A.L.present (proposal r h x t)) :
    ∃ v, last r h x v t ∧ storedAt r h x v ∧
      proposal r h x t = fromRow r h x v := by
  have z := mt (proposal_marked r h x t).mpr (fun p => e (A.L.holes p))
  rw [proposal,ite_eq_right z] at e ⊢
  split at e
  · rename_i k
    rw [dite_eq_left k]
    refine ⟨_,latest r h x g t k,?_,rfl⟩
    exact picked r h g e
  · exact False.elim (e A.L.vacancy.empty)

/-- Every occupied decoded site has
the exact latest candidate required in
the legality proof, and passes all the
packet and utility checks at its captured date. -/
theorem actual (g : discrete h) {x : ℤ} {t : Time} (e : A.L.present (decoded r h x t)) :
    ∃ v, last r h x v t ∧ storedAt r h x v ∧
      decoded r h x t = fromRow r h x v := by
  have pass := retain r h (alone r h e)
  rw [pass] at e ⊢
  exact proposal_actual r h g e

end
end Gacs.Paper.Nineteen
