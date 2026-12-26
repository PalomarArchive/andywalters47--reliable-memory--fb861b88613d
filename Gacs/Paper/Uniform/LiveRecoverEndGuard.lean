module

public import Gacs.Paper.Uniform.LiveRecoverTileGuard

/-! §§13.3,19.1. The final sixteen writes use only dedicated scratch registers, then a single copy to the declared narrow destination. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

open Parity.Pulse
variable {M z : ℕ} {q : Level}

namespace Point

def allowed (d : Addr) (t : Addr × Operand) : Prop :=
  (t.1.val = d.val ∨ 112 ≤ t.1.val) ∧ own t.1.val ∧ inputs (fresh t.1.val) t.2.lower

theorem permitted {u : Addr × Operand} {d : Addr} {c a b : Bool}
    (h : d.val < 60) (m : u ∈ patch d c a b) : allowed d u := by
  simp only [patch,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases c <;> simp [allowed,own,fresh,inputs,Operand.lower,Slot.boxes] <;> omega

theorem safePatch {d : Addr} (D : ℕ) (a b : Line) (h : d.val < 60) :
    Pulse.safe M (sweep d D a b z) := by
  intro i e
  let c := patch d (decide (i<D)) (a i) (b i)
  cases u : c[z]? with
  | none =>
    apply Pulse.quiet
    change issue c z = _
    rw [issue,u]
  | some t =>
    have g := permitted h (List.mem_of_getElem? u)
    exact Pulse.solo e (by change issue c z = _;rw [issue,u]) g.2.1 g.2.2

end Point

theorem finishGuard {d : Point.Addr} {a b : Line} (room : H ≤ M) (out : d.val < 60) :
    ∀ z, Pulse.safe M (finalize q H d a b z) :=
  Pulse.combine (stageGuard room) (fun _ => Point.safePatch _ _ _ out)

end Gacs.Paper.Uniform.Live.Recover.Test

