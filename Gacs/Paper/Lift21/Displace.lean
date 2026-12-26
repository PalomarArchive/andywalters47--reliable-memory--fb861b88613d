module

public import Gacs.Paper.Lift21.Fight

/-! D → 21.9. Connect sustained calls of the local contest rule to one real addition at the winning side. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Twelve Thirteen Fourteen

/-- One extra call after the longest possible Die countdown. -/
def responseCalls := 2*p₁+2

variable {s : Level} (line : ℕ → Ten.Input (Sprout s))
    (j : Bool) (timer : ℕ → Timer p₁) (r : Time)

def enteredAt (k : ℕ) :=
  ∃ i : Address s, (line k).center.kind = .latent ∧
    ((line k).side j).addr.val = i.val + sign j ∧
    (line (k+1)).center.toCell =
      animate (line k).center.toCell ((line k).side j).toCell .germ i

def uncaptured (k : ℕ) := ∀ i < k, ¬enteredAt line j i

/-- The effects of the old-letter write for the two adjacent
actions that are used. An interrupted contest must be justified
separately. The latent target gives priority to this live offer. -/
structure Service : Prop where
  die : ∀ k < responseCalls, uncaptured line j k → (line k).center.kind = .germ → action r (line k) j = .die →
    match next (timer k) with
    | none => (line (k+1)).center.kind = .latent
    | some t => (line (k+1)).center.kind = .germ ∧ timer (k+1) = t
  animate : ∀ k < responseCalls, uncaptured line j k → (line k).center.kind = .latent →
    action r (line k) j = .animate → enteredAt line j k

variable {line j timer r}

/-- Actual entry copies the donor's report, gives consecutive
addresses, and establishes the sibling relation at the read. -/
theorem linked {k : ℕ} (e : enteredAt line j k) (g : ((line k).side j).kind = .germ) :
    (line (k+1)).center.kind = .germ ∧
    (line (k+1)).center.size = ((line k).side j).size ∧
    siblings (line (k+1)).center.toCell ((line k).side j).toCell j := by
  obtain ⟨i,_,z,a⟩ := e
  have d : compatible ((line k).side j).toCell j .germ := by
    simp [compatible,g,Kind.live]
  change (line (k+1)).center.toCell.kind = .germ ∧ _ ∧ _
  rw [a]
  exact ⟨rfl,rfl,(animation _ _ j z d).1⟩

/-- An uninterrupted run of 14.16 through an arbitrary initial
countdown and the following animation writes a genuine new cell. -/
theorem Service.displaced (d : Service line j timer r)
    (p : ∀ k < responseCalls, uncaptured line j k → responding (line k) j r)
    (h : (line 0).center.kind = .germ ∨ (line 0).center.kind = .latent) :
    ∃ k < responseCalls, enteredAt line j k := by
  by_contra miss
  have more (k) (v : k < responseCalls) : uncaptured line j k :=
    fun i hi g => miss ⟨i,hi.trans v,g⟩
  apply miss
  have pos : 0 < p₁ := by decide
  let rec u (k : ℕ) : (line k).center.kind = .germ →
      k + Fourteen.left (timer k) < responseCalls →
      ∃ l < responseCalls, enteredAt line j l := by
    intro g z
    have a : k < responseCalls := by omega
    have e := d.die k a (more _ a) g ((p k a (more _ a)).1 g)
    cases f : next (timer k) with
    | none =>
      rw [f] at e
      have v := (Fourteen.range (timer k) pos).1
      have b : k+1 < responseCalls := by omega
      exact ⟨k+1,b,d.animate _ b (more _ b) e ((p _ b (more _ b)).2 e)⟩
    | some t =>
      rw [f] at e
      obtain ⟨v,w⟩ := e
      have q := drops (timer k) pos f
      exact u (k+1) v (by rw [w]; omega)
  termination_by responseCalls-k
  decreasing_by omega
  rcases h with g|g
  · exact u 0 g (by have := (Fourteen.range (timer 0) pos).2; unfold responseCalls; omega)
  · exact ⟨0,by decide,d.animate 0 (by decide) (more 0 (by decide)) g ((p 0 (by decide) (more 0 (by decide))).2 g)⟩

end
end Gacs.Paper.Lift21
