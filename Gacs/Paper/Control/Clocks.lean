module

public import Gacs.Paper.Control.Service

/-! The §15.12 and §15.16 clocks in the physical input conventions. On this robust medium the facts hold even on unattained rows of the local table. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

/-- No normalization exception is needed for 14.22 in the control alphabet. -/
theorem raw_service (a : Follows (ports (alphabet s) i) d)
    (l : i.center.2.kind.live) (m : d.kind.live) :
    Gap15.clearStep (read i) i.center.2.markWait i.center.2.release =
      (d.repair.healing,d.repair.decaying,d.markWait,d.release) := by
  rw [← masked_eq] at a
  rw [← service_masked]
  exact a.service l m

/-- The unchanged actual exposed Member tests feed both clocks. -/
theorem raw_decay (a : Follows (ports (alphabet s) i) d)
    (k : i.center.2.kind = .member) (m : d.kind.live) (u : anyExposed (read i)) :
    (Fifteen.decay (read i) i.center.2.slow).2 = some d.slow := by
  rw [← masked_eq] at a
  rw [← decay_masked]
  exact a.decay k m ((any_masked i).mpr u)

/-- The priority invocation at an exposed Member is read at this same switch. -/
theorem raw_priority (a : Follows (ports (alphabet s) i) d)
    (k : i.center.2.kind = .member) (m : d.kind.live) (u : anyExposed (read i))
    (v : i.center.2.decaying = true) :
    Fourteen.next i.center.2.death = some d.death := by
  rw [← masked_eq] at a
  exact a.charges k m ((any_masked i).mpr u) v

variable (r : Rates s) (h : History ℤ (S s))

def clearClock : Gap15.ClearClock (fields r h) releaseDelay where
  wait v := v.2.release
  birth _ _ q := (follows q).loaded
  update i _ q l m := ⟨i,rfl,fun _ => rfl,raw_service (follows q) l m⟩

/-- The physical edge budget's two writer conditions hold for the one common update. -/
theorem writes : (fields r h).writes := by
  intro i z q p l m u
  exact ⟨(clearClock r h).active _ _ q p l m (.inl u),
    fun k => raw_decay (follows q) k m u⟩

end
end Gacs.Paper.Control
