module

public import Gacs.Paper.Control.Tables

/-! The service assumptions in Gap15 are stated on raw letters. A latent side has no active Healing count or viable sibling link. This identifies the raw and visible calculations, without assuming the side's adjacency bit is false. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} (i : Input (S s))

/-- Masking a physically unavailable side does not remove any sibling of the old center. -/
theorem paired_masked (j : Bool) :
    paired (cells (masked i)) j ↔ paired (cells i) j := by
  by_cases p : i.center.2.kind ≠ .vac
  · by_cases q : (i.side j).2.kind.live
    · have a : (masked i).side j = i.side j := ite_eq_left q
      have b : (masked i).adjacent j = i.adjacent j := ite_eq_left ⟨p,q⟩
      change ((masked i).adjacent j ∧
          siblings i.center.2.repair.toCell ((masked i).side j).2.repair.toCell j) ↔ _
      rw [a,b]
      rfl
    have a : (masked i).side j = vac s := ite_eq_right q
    have b : ((masked i).side j).2.kind = .vac := by rw [a]; rfl
    exact ⟨fun t => False.elim (t.2.2.1.1 b),fun t => False.elim (q t.2.2.1)⟩
  exact ⟨fun t => False.elim (p t.2.1.1),fun t => False.elim (p t.2.1.1)⟩

/-- An actual old edge is exposed on precisely the same sides before and after masking. -/
theorem exposed_masked (j : Bool) : exposed (cells (masked i)) j ↔ exposed (cells i) j := by
  unfold exposed
  rw [paired_masked]
  rfl

/-- The exposure flag in the physical service criterion can be read on the actual masked tuple. -/
theorem any_masked : anyExposed (read (masked i)) ↔ anyExposed (read i) :=
  exists_congr (exposed_masked i)

/-- The higher-load test cannot see stale data stored under a latent or vacant kind. -/
theorem higher_masked : Fourteen.higher (read (masked i)) ↔ Fourteen.higher (read i) := by
  apply exists_congr
  intro j
  have a : ((masked i).side j).2.repair.healing = (i.side j).2.repair.healing := by
    by_cases t : (i.side j).2.kind.live
    · rw [show (masked i).side j = i.side j from ite_eq_left t]
    rw [show (masked i).side j = vac s from ite_eq_right t]
    change (0 : Reach) = (if (i.side j).2.kind.live then (i.side j).2.healing else 0)
    exact (ite_eq_right t).symm
  refine and_congr Iff.rfl ?_
  change _ < ((masked i).side j).2.repair.healing.val ↔ _
  rw [a]
  rfl

/-- The same holds for a higher load on a neighbor that is not dying: a hidden side has no load. -/
theorem live_masked : Gap15.higherLive (read (masked i)) ↔ Gap15.higherLive (read i) := by
  apply exists_congr
  intro j
  by_cases t : (i.side j).2.kind.live
  · have a : (read (masked i)).side j = (read i).side j :=
      congrArg (fun z : S s => z.2.repair) (show (masked i).side j = i.side j from ite_eq_left t)
    rw [a]
    rfl
  have a : ((read (masked i)).side j).healing.val = 0 := by
    change ((masked i).side j).2.repair.healing.val = 0
    rw [show (masked i).side j = vac s from ite_eq_right t]
    rfl
  have b : ((read i).side j).healing.val = 0 := by
    change (if (i.side j).2.kind.live then (i.side j).2.healing else (0 : Reach)).val = 0
    rw [ite_eq_right t]
    rfl
  rw [a,b]
  exact ⟨fun h => (Nat.not_lt_zero _ h.2.1).elim,fun h => (Nat.not_lt_zero _ h.2.1).elim⟩

theorem unsettled_masked : Gap15.unsettled (read (masked i)) ↔ Gap15.unsettled (read i) :=
  or_congr (any_masked i) (and_congr (higher_masked i) (not_congr (live_masked i)))

/-- The actual delayed-control calculation is identical on the raw and masked inputs. -/
theorem service_masked :
    Gap15.clearStep (read (masked i)) i.center.2.markWait i.center.2.release =
    Gap15.clearStep (read i) i.center.2.markWait i.center.2.release := by
  rw [← service_eq,← service_eq]
  have r : (read (masked i)).center = (read i).center := rfl
  have a : Gap15.slowMark (read (masked i)) i.center.2.markWait ↔
      Gap15.slowMark (read i) i.center.2.markWait := by
    simp only [Gap15.slowMark,Gap15.quickMark,any_masked,higher_masked,live_masked,r]
  by_cases t : Gap15.slowMark (read i) i.center.2.markWait <;>
    simp [service,any_masked,higher_masked,r,a,t]

/-- In particular the raw argument of 15.1 cannot accidentally read a hidden side. -/
theorem decay_masked :
    decay (read (masked i)) i.center.2.slow = decay (read i) i.center.2.slow := by
  have r : (read (masked i)).center = (read i).center := rfl
  simp only [decay,decayCall,any_masked,r]
  by_cases a : (read i).center.decaying = true ∧ anyExposed (read i) <;> simp [a]

end
end Gacs.Paper.Control
