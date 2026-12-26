module

public import Gacs.Paper.S20.AttributionFacing

/-! §20.6 → §21.8. Pin the crossing and the color lineage on a
single path. Prove equivalence to the exact consumer, and isolate
the genuinely spatial part of the crossing. -/

@[expose] public section

namespace Gacs.Paper.Twenty.Attribution
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} (q : Scheme b) (w : Sample b)
    (n : ℕ) (x : ℤ) (a : ℕ)

/-- Both jobs from §20.6 at an arbitrary point under the two actual
guards. No previously selected upper date or synchronous tiling. -/
def Target : Prop :=
  ∀ u t, downward w n u t → controlledUp (scheme q) w n u t →
    crossed (scheme q) w n u t ∧
    ∀ y v, across b.plan n u y → recent b.plan n (due b.plan n t) v →
      live q w n v y → Lineage (scheme q) w n u t y v (visible q w n y v)

/-- The controlled strip includes its centered tile, so an upper hit
always exists when the actual consumer will ask for one. -/
theorem target_iff : Target q w n ↔ arms (scheme q) w n := by
  constructor
  · intro h y v d top _ _ _ _
    obtain ⟨c,k⟩ := h y v d top
    refine ⟨c,?_⟩
    intro u t hue m before read
    obtain ⟨liveHere,rfl⟩ := shown_letter q w n read
    exact k u t m before liveHere
  intro h y v d top
  have paid : downArea b.plan n y (SelfOrg.centered b.plan n y) := by
    unfold downArea SelfOrg.centered trickleReach
    rw [abs_of_nonpos (by omega)]
    omega
  obtain ⟨r,date,z,val,near,seen⟩ := (top _ paid).2
  obtain ⟨k,p⟩ := h y v d top z r val ⟨near,date,seen⟩
  exact ⟨k,fun u t m before alive => p u t _ m before (displayed q w n t alive)⟩

/-- The only unresolved contact is a gap between the ends of two
distinct visible upper bodies. The two can have different dates.
Only a meeting inside the charged time interval is needed. -/
def Gap : Prop :=
  bare q w n x a → ∀ l u r t, Facing q w n x a l u r t →
    ∃ v, v ≤ (due b.plan n a:Time) ∧ roomBefore b.plan n a v ∧
      meeting (scheme q) w n x v

theorem fill (top : controlledUp (scheme q) w n x a) (gap : Gap q w n x a) :
    crossed (scheme q) w n x a := by
  by_cases empty : bare q w n x a
  · obtain ⟨l,u,r,t,pair⟩ := facing q w n x a top empty
    exact gap empty l u r t pair
  unfold bare at empty
  push Not at empty
  obtain ⟨z,r,seen,left,right⟩ := empty
  exact covered_point q w n x a seen.1 seen.2 left right

end
end Gacs.Paper.Twenty.Attribution
