module

public import Gacs.Paper.Uniform.LiveHand

/-! §19.5. The final bit capture on this age and all
subsequent writes up to the local Initialize. Combines
the real header history with the real argument history. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  (w : Trace v z) (r : Fin 3) {i : ℤ} {k : ℕ}
  (a : inside z.bottom i) (b : Funded v z)

namespace Trace
include a b

private theorem protect (e : i.toNat = (layout (machine v) z).base+k)
    (h : k < 3*(layout (machine v) z).word) (t : ℕ)
    (lo : stamp z.bottom i r (layout (machine v) z) k < t) (hi : t ≤ loadAt z.bottom i r) :
    Keeps v z k (w.row (stamp z.bottom i r (layout (machine v) z) k) i) (w.row t i) := by
  have f := prior _ _ r a b.quarter.1
  induction t, lo using Nat.le_induction with
  | base =>
    obtain ⟨g,q⟩ := w.switch (stamp z.bottom i r (layout (machine v) z) k) (by omega) i a
    rw [q]
    exact Keeps.first g
  | succ n l ih =>
    have u : n < 132*z.bottom.process := by omega
    obtain ⟨g,q⟩ := w.switch n u i a
    rw [q]
    exact Keeps.next (ih (by omega)) (w.seen u a b (by omega))
      ((w.ordinal u a).trans e) (later w r a b h b.post l hi) g

variable (u : Inputs w r)
include u

theorem arrival (e : i.toNat = (layout (machine v) z).base+k)
    (h : k < 3*(layout (machine v) z).word) :
    Arrived v z k (w.row (loadAt z.bottom i r) i) := by
  have t := (trail _ i r _ k a b.quarter.1 h b.post 0 (Nat.zero_le _)).2.1
  simp only [moment,Nat.sub_zero] at t
  refine ⟨copyAt w r a b u e h,?_⟩
  change Keeps v z k (line w r i _ _ 0) _
  simp only [line,moment,Nat.cast_zero,sub_zero,Nat.sub_zero]
  exact w.protect r a b e h _ t le_rfl

theorem initialized : Setting v z (w.row (loadAt z.bottom i r) i) := by
  have l := w.level (loadAt z.bottom i r) i a
  refine ⟨l,b.shape _ l,⟨w.past b r a⟩,?_⟩
  unfold needs
  rw [w.ordinal (prior _ _ r a b.quarter.1) a]
  intro y e
  unfold Geometry.reach at e
  exact w.arrival r a b u (by omega) (by omega)

end Trace
end
end Gacs.Paper.Uniform.Live.Desk.Wave

