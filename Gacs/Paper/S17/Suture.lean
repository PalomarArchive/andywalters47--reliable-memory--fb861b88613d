module

public import Gacs.Paper.S17.Asynchronous

/-! Lemma 17.2(4) into §20. Produce a physical common domain
from the observed shoulder writes, two visits per service window
and the retained pre-healing geometry. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {v w : Beam s} {T N t : ℕ}

def kept (v : Beam s) (t : ℕ) :=
  ∀ x y, x ≤ y → y ≤ t → ∀ i, i ≤ v.d → line v x i ≤ line v y i

/-- Actual switch logs preserve the pre-contact invariants.
In particular the delayed reads refer to legal earlier shoulders. -/
theorem log_invariant (h : Logs v w T N) (l : t < N) (x : pending v w t) :
    intact v w t ∧ intact w v t ∧ line v t 0 + line w t 0 ≤ -3 := by
  have off : ∀ r, r < N → pending v w r →
      slope (line v r) v.d → slope (line w r) w.d →
      kept v r → kept w r → line v r 0 + line w r 0 ≤ -3 →
      eligible v w r ∧ eligible w v r := by
    intro r u p a b j k m
    obtain ⟨d,e⟩ := h.call r u p
    have y := j 0 r (Nat.zero_le _) le_rfl 0 (Nat.zero_le _)
    have z := k 0 r (Nat.zero_le _) le_rfl 0 (Nat.zero_le _)
    have g := h.first
    have f := h.opposed
    refine ⟨⟨d.aligned,d.pulses,?_,a⟩,e.aligned,e.pulses,?_,b⟩
    · unfold fracture
      rw [seam_jump d.aligned f (by omega) m]
      omega
    unfold fracture
    rw [seam_jump e.aligned (by rw [f,Bool.not_not]) (by omega) (by omega)]
    omega
  induction t with
  | zero =>
    have j (b : Beam s) : kept b 0 := by
      intro u v z q i _
      rw [show u = v by omega]
    have y := off 0 l x (initial_slope v) (initial_slope w) (j v) (j w) h.gap
    exact ⟨⟨fun q p => Nat.eq_zero_of_le_zero p ▸ y.1,j v⟩,
      ⟨fun q p => Nat.eq_zero_of_le_zero p ▸ y.2,j w⟩,h.gap⟩
  | succ t ih =>
    have y : pending v w t := fun i p => x i (by omega)
    obtain ⟨a,b,c⟩ := ih (by omega) y
    obtain ⟨p,q⟩ := h.call t (by omega) y
    obtain ⟨m,f⟩ := preserve a p
    obtain ⟨n,g⟩ := preserve b q
    have d := unresolved a b p q h.opposed (h.meet _ l.le) (x _ le_rfl) c
    obtain ⟨j,k⟩ := off _ l x m n f g d
    refine ⟨⟨?_,f⟩,⟨?_,g⟩,d⟩
    · intro u r
      rcases eq_or_lt_of_le r with rfl|r
      · exact j
      exact a.1 u (by omega)
    intro u r
    rcases eq_or_lt_of_le r with rfl|r
    · exact k
    exact b.1 u (by omega)

/-- Effective flags can be calculated after the fact from the
actual reads. No exact switch-time read is required. -/
theorem regularized (h : Logs v w T N) : Pairing (effective v w) (effective w v) T N := by
  refine ⟨h.faces,h.opposed,?_,?_,h.meet,?_,?_⟩
  · rw [effective_line,effective_line]
    exact h.first
  · rw [effective_line,effective_line]
    exact h.gap
  · intro t l p
    have f := log_invariant h l p
    obtain ⟨c,d⟩ := h.call t l p
    exact ⟨normalized c f.1,normalized d f.2.1⟩
  intro q
  obtain ⟨a,b⟩ := h.fair q
  have c : ∀ t, t < N → pending v w t := fun t k u y => q u (y.trans k.le)
  exact ⟨fair_read (fun u l => ⟨(log_invariant h l (c u l)).1,
      (h.call _ l (c u l)).1⟩) a,
    fair_read (fun u l => ⟨(log_invariant h l (c u l)).2.1,
      (h.call _ l (c u l)).2⟩) b⟩

/-- A pre-damage colony with the stated retained endpoints and
the local marked observations reaches a simultaneous full chain
across the actual seam. The two neighbouring reads may have
different observation dates before their switches. -/
theorem suture (h : Logs v w T N) (r : Anchorage v w)
    (a : 2*v.d*T ≤ N) (b : 2*w.d*T ≤ N) : ∃ t, t ≤ N ∧ sewn v w t := by
  have m : available (effective v w) (effective w v) := by
    unfold available
    rw [effective_line,effective_line]
    exact enough r
  exact close (v := effective v w) (w := effective w v) (regularized h) m a b

end
end Gacs.Paper.Seventeen
