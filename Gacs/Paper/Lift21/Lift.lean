module

public import Gacs.Paper.Lift21.Hole

/-! C → SelfOrg.SelfOrganization → Strong.Target. Equation (21.23) on the whole line with unchanged law, initialization, clock and perturbation. The remaining one-strip reserve is reduced in the next file. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b) (n : ℕ) (a : ℤ)

def starts (w : Sample b) := w 0 = fun _ => b.init m.msg

def calm (w : Sample b) :=
  clear b n (roomL b.plan n a) (endDate b.plan n) (X b.plan n) (Ysize b.plan n) w

def residual : Set (Sample b) :=
  {w | starts m w ∧ calm n a w ∧ prepared n a m u w ∧ w ∈ poor m u (n+1) a}

def TransferCost := ∀ j x,
  paid m (band b.plan (j+1) x) (residual m u j x) (θ c b.plan j)

/-- After paying the F₁ and F₂ reserves, the only remaining
obligation for one strip is the initially valid, undamaged,
one-hole exception of 21.12. No conditioning on clean histories. -/
theorem split (hf : Ready b.plan) {w : Sample b} (h : starts m w)
    (miss : w ∈ poor m u (n+1) a) :
    w ∈ (damage n a b ∪ pairEvent n a m u) ∪ residual m u n a := by
  by_cases d : w ∈ damage n a b
  · exact Or.inl (Or.inl d)
  by_cases p : w ∈ pairEvent n a m u
  · exact Or.inl (Or.inr p)
  exact Or.inr ⟨h,undamaged d,except_one n a m u hf p,miss⟩

/-- The single-strip induction step retains a local payment
certificate. Products of these certificates include all combinations
of the three failure causes from different strips. -/
theorem step (hc : 1 < c) (hf : Ready b.plan) (h : fundedAt m u n)
    (lift : ∀ z, paid m (band b.plan (n+1) z) (residual m u n z) (θ c b.plan n)) :
    fundedAt m u (n+1) := by
  intro x
  have d : 0 ≤ SelfOrg.loss b.plan m.η n :=
    mul_nonneg (zero_le_one.trans (funded_read b.plan n))
      (positive b.plan.large m.pos n).1.le
  have p : 0 ≤ pairPrice c b.plan n := sq_nonneg _
  have t : 0 ≤ θ c b.plan n := (Real.exp_pos _).le
  have total := add (add (damage_paid n x m) (pairs_paid n x m u h) d p)
    (lift x) (add_nonneg d p) t
  refine reduce total (Set.Subset.refl _) ?_ (recursion c b.plan n hc hf m.pos m.small)
  exact m.runs.2.1.mono fun w good => split m u n x hf good

/-- The whole-line conclusion of 21.14 for every date in B
follows from the single-level residual obligations, starting with the
actual latent input. The stronger local induction supplies the weaker
input bound as well. -/
theorem lift_all (hc : 1 < c) (hf : Ready b.plan) (h : TransferCost m u) :
    ∀ j, fundedAt m u j ∧ probabilistic m u j := by
  intro j
  have a : fundedAt m u j := by
    induction j with
    | zero => exact first m u
    | succ i ih => exact step m u i hc hf ih (h i)
  exact ⟨a,distribution j m u a⟩

/-- B's self-organization interface from a reserve just for the
21.12 residual. No inference from marginal bounds to joint ones
is used. The stronger induction already covers every starting date. -/
theorem organization (hc : 1 < c) (hf : Ready b.plan)
    (h : TransferCost m u) : SelfOrganization m u :=
  fun j _ => (lift_all m u hc hf h (j+1)).2

end
end Gacs.Paper.Lift21
