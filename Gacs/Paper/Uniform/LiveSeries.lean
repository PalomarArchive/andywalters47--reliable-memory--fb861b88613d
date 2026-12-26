module

public import Gacs.Paper.Uniform.LivePhase

/-! One actual clean colony under the common rule. The
physical equality is the raw switch on the old triple,
including all stored bits. The health and phase hypotheses
belong to the control invariant. The decoder is separate. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} (v : Literal p m) (z : Sample)
set_option genInjectivity false in
structure Trace where
  row : ℕ → ℤ → Sample
  level : ∀ t i, inside z.bottom i → (row t i).s = z.bottom
  room : ∀ t i, inside z.bottom i → utility (row t i).s ≤ (row t i).slots.utility
  address : ∀ t, t < 132*z.bottom.process → ∀ i, inside z.bottom i → (Access.current (row t i)).head.addr = i
  member : ∀ t, t < 132*z.bottom.process → ∀ i, inside z.bottom i →
    (row t i).data.center.2.1.kind = .member
  clock : ∀ t, t < 132*z.bottom.process → ∀ i, inside z.bottom i → 65*z.bottom.Q ≤ t →
    Eval.age (row t i) = count z.bottom i t % z.bottom.U
  legal : ∀ t, t < 132*z.bottom.process → ∀ i, inside z.bottom i → Table.clean (row t i)
  switch : ∀ t, t < 132*z.bottom.process → ∀ i, inside z.bottom i →
    ∃ g, row (t+1) i = Boot.observe (machine v) (row t i) g
  sides : ∀ t, t < 132*z.bottom.process → ∀ i, inside z.bottom i → coupling (row t i) (row t) i

namespace Trace
variable {v z} (w : Trace v z) {t : ℕ} {i : ℤ} (h : t < 132*z.bottom.process)
  (a : inside z.bottom i)

theorem ordinal (b : t < 132*z.bottom.process) (a : inside z.bottom i) :
    Boot.ordinal (w.row t i) = i.toNat := by
  exact congrArg Int.toNat (w.address _ b _ a)

theorem roomAt (t : ℕ) (a : inside z.bottom i) : Boot.fullWidth Access.Local (w.row t i) :=
  reservedLow _ (w.room t i a)

include h a
theorem age (lo : 65*z.bottom.Q ≤ t) : Eval.age (w.row t i) = count z.bottom i t :=
  (w.clock t h i a lo).trans (Nat.mod_eq_of_lt (count_lt _ _ (by have := stages z.bottom; omega)))

theorem live : Boot.live (w.row t i) := by
  unfold Boot.live
  rw [w.member _ h _ a]
  decide

theorem proper : Eval.Proper Uniform.device (Eval.Buffer Tips) (w.row t i) := by
  have g := (Control.with_result (w.row t i).old
    (w.row t i).old.center.2.result).remains (w.live h a)
  rw [Control.put_kind] at g
  exact ⟨w.legal _ h _ a,g,(w.live h a).1,reservedTape _ (w.room _ _ a)⟩

theorem fieldAt : read (w.row (t+1) i) = field (machine v) (w.row t i) := by
  obtain ⟨g,e⟩ := w.switch _ h _ a
  rw [e]; rfl

theorem seen (b : Funded v z) (u : 0 < t) : Seen v z (w.row t i) := by
  have l := w.level t i a
  obtain ⟨g,e⟩ := w.switch (t-1) (by omega) i a
  rw [Nat.sub_add_cancel u] at e
  exact ⟨w.proper h a,b.shape _ l,l,w.row (t-1) i,g,e,w.legal _ (by omega) _ a,
    (Boot.wide _ _ (w.roomAt (t-1) a)).1,w.live (by omega) a⟩

theorem progress (r : Fin 3) (l : origin z.bottom r ≤ count z.bottom i t)
    (u : count z.bottom i t < origin z.bottom r + Eval.span z.bottom) :
    Eval.active (w.row t i) ∧ Eval.tick (w.row t i) = offset z.bottom i r t ∧
      Eval.block (w.row t i) = r.val := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := active z.bottom i r l u
  unfold Eval.active Eval.tick Eval.block
  rw [w.level _ _ a,w.age h a (warm a₁)]
  exact ⟨⟨a₁,a₂⟩,a₃,a₄⟩

end Trace
end
end Gacs.Paper.Uniform.Live.Desk.Wave

