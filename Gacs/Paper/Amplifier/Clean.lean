module

public import Gacs.Paper.Amplifier.Orbit

/-! Consumer E, §20.1–2 to 11.7. These
are the deterministic conclusions of F's
legality, attribution, dwell, retrieval and
growth arguments for one adjacent pair.
There is no estimate or random coin in them. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} {S D : Type}
    (M : Ten.Rob S D) (h : History ℤ S)

open Ten (dates12 date0 validStep atomic)

structure Computed : Prop where
  regular : Regular M.L.vacancy M.B h
  comp : ∀ x a, Ten.clear M.L M.B M.P.upper h x a false →
    ∀ u v, dates12 M.L M.P h x a u v → validStep M.L M.Tr h x v
  birth : ∀ x a, Ten.clear M.L M.B M.P.upper h x a true →
    ∀ v, date0 M.L M.P h x a v → validStep M.L M.Tr h x v
  origin : ∀ x a, Ten.clear M.L M.B M.P.upper h x a true →
    ∀ v, date0 M.L M.P h x a v →
      (∃ j, Ten.byArm M.L M.Tr M.B h x M.P.lower v j) ∨ Ten.isolatedBefore M.L M.B h x v
  dwell : ∀ x a, Ten.clear M.L M.B M.P.upper h x a false →
    ¬Ten.short M.L M.P h x a
  ongoing : ∀ x a, Ten.clear M.L M.B M.P.upper h x a true →
    ∀ y, |y-x| ≤ (M.B:ℤ) → ¬Ten.long M.L M.P h y a
  retrieval : ∀ x a, Ten.clear M.L M.B M.P.upper h x a true →
    ∀ u v, dates12 M.L M.P h x a u v → atomic M.L M.Tr M.B M.P h x u v
  growth : ∀ x a, Ten.clear M.L M.B M.P.upper h x a true →
    ¬Ten.noBirth M.L M.Tr M.B M.P h x a

/-- The individual §20 conclusions
exclude all deterministic violations,
including the upper period test on an
unfinished dwell and the wider tests. -/
theorem robust_checks (p : Computed M h) : Fourteen.passed M h := by
  intro x a i other free bad
  cases i with
  | rand j => exact other j rfl
  | dwell => exact p.dwell x a free bad
  | legalComp => obtain ⟨u,v,z,g⟩ := bad; exact g (p.comp x a free u v z)
  | newborn => obtain ⟨v,z,g⟩ := bad; exact g (p.origin x a free v z)
  | legalBirth => obtain ⟨v,z,g⟩ := bad; exact g (p.birth x a free v z)
  | trans =>
    rcases bad with ⟨u,v,z,g⟩|⟨y,b,g⟩
    · exact g (p.retrieval x a free u v z)
    exact p.ongoing x a free y b g
  | noBirth => exact p.growth x a free bad

variable (u : Orbit b) (m : Trial b c)

/-- In the physical history all the
deterministic checks hold even on paths
where some attempted updates are wrong.
The extra bit labels exactly these faults. -/
theorem ground (w : Sample b) : reliable u m 0 w := by
  refine ⟨⟨Ten.regular b.tr w,rfl⟩,?_⟩
  intro x a i e k l
  apply Ten.prohibited (x := x) (a := a) (w := w) b.marked e
  change w ∈ {q | Ten.broken b.tr q x a i}
  rw [← firstEvent b.latent b.fit b.marked b.plan m.pos (below m)]
  exact ⟨k,l⟩

def StepClean := ∀ n w, w ∈ starts m → reliable u m n w →
  propagate u n w ∧ Computed (rob u m (n+1)) (hist u (n+1) w)

/-- The clean step gives every regular
projected history, its damage identity and
the deterministic checks by induction on
the single physical path. -/
theorem deterministic (h : StepClean u m) {w : Sample b} (e : w ∈ starts m) (n : ℕ) :
    reliable u m n w := by
  induction n with
  | zero => exact ground u m w
  | succ n ih =>
    obtain ⟨p,a⟩ := h n w e ih
    exact ⟨⟨a.regular,carry_scars u ih.1 p⟩,robust_checks _ _ a⟩

end
end Gacs.Paper.SelfOrg
