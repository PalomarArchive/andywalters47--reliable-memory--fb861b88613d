module

public import Gacs.Paper.Time19.PressureCountMargin

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem backSpan.reserve {s : Level} {n : ℕ} (pos : 0 < n) :
    backSpan s n ≤ (↑(1000*n:ℕ):Time)*(s.low/4) := by
  calc
    _ ≤ (2*(n:Time)+4)*(3*s.low) :=
      mul_le_mul_of_nonneg_left (limits s).2.2.2.2 zero_le
    _ = ((6*n+12:ℕ):Time)*s.low := by push_cast;ring
    _ ≤ ((250*n:ℕ):Time)*s.low :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
    _ = _ := by push_cast;ring

theorem Counting.before (h : Counting e c k u) (seed : Seeded) (ok : Ordered e c u)
    (st : stands e c i u) : beforeSize (col e.j c i.val u) := by
  obtain ⟨first,last⟩ := h.sameStage seed ok st
  have eq : threshold (col e.j c i.val u) = threshold (col e.j c k.val u) := by
    unfold threshold
    rw [first,last]
  refine ⟨st.on,?_⟩
  rw [eq]
  exact (Nat.add_le_add_right (h.range seed ok st).1 _).trans_lt h.read.before.2

theorem calmAt_proof : CalmAt := by
  intro seed g e c u ok k h i st t early near
  have width : 0 < radius e c k u := (h.read.1.ready seed ok.clear ok.cap le_rfl).2.2.1
  have price := near.trans (add_le_add_right (backSpan.reserve width) _)
  have phase : 1000*radius e c k u+2 ≤ agePhase (col e.j c i.val u) := by
    have span := h.read.mature seed ok
    have hi := (h.range seed ok st).2
    unfold agePhase radius
    rw [(h.sameStage seed ok st).1]
    unfold datedAge at hi span
    omega
  have calm (w : Time) (tw : t ≤ w) (wu : w ≤ u) := ageSpan seed (ok.clear i u le_rfl st).1 ok.cap
    (h.before seed ok st) wu (price.trans (add_le_add_left tw _)) phase
  have mark (w : Time) (tw : t ≤ w) (wu : w ≤ u) : markedAt e (body e.j c i.val) i.val w :=
    ⟨(calm w tw wu).1.1,(congrArg Subtype.val (calm w tw wu).2.2.1).trans st.addr⟩
  have now := calm t le_rfl early
  have past : (onset e c i:Time) ≤ t := by
    by_contra late
    have lt := lt_of_not_ge late
    exact onset_clear (fun z => by rw [z] at lt; simp at lt) (mark _ lt.le st.from₀)
  exact ⟨⟨(mark t le_rfl early).1,(mark t le_rfl early).2,past⟩,now.1,now.2.1⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
