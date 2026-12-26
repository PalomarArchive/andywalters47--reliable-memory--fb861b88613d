module

public import Gacs.Paper.Amplifier.OneSelect
public import Gacs.Paper.Amplifier.Work
public import Gacs.Paper.Amplifier.Clean

/-! Consumer E, Algorithm 19.7 and the
random part of 20.2. F must exhibit a
predictable choice of the first cell's
lower switch pair, and equality of the
actual upper Rand bit to that sample when
the work area has escaped lower damage. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Seven (Selector filtration Condition region covers)
variable {b : Bottom} {c : ℝ} (u : Orbit b) (m : Trial b c)
    (n : ℕ) (x : ℤ) (a : Time)

def picked (j : Bool) (k : Condition Time) : Set (Sample b) :=
  {w | ∃ t, k = (.test t,future b.plan n x t) ∧ w ∈ compEvent u m n (.rand j) x t}

/-- A selected lower anchor is charged
once. A test with an inconsistent window
can never match the actual choice. -/
theorem single_coin (p : randomPaid u m n) (j : Bool) (k : Condition Time) :
    covers m.matrix (region k.2) (picked u m n x j k) (price m n) := by
  by_cases h : ∃ t, k = (.test t,future b.plan n x t)
  · obtain ⟨t,rfl⟩ := h
    refine Seven.monotone (p j x t) Set.Subset.rfl ?_ le_rfl
    rintro w ⟨s,e,r⟩
    have g : t = s := Seven.Kind.test.inj (congrArg Prod.fst e)
    rwa [g]
  · have bad : picked u m n x j k = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ e => h ⟨_,e.choose_spec.1⟩
    rw [bad]
    exact Seven.impossible _ _ _

def guarded (w : Sample b) (r s : Time) :=
  let M := rob u m n
  Ten.clear M.L M.B M.P.upper (hist u n w) x a false ∧
    Ten.dates12 M.L M.P (hist u n w) x a r s ∧ M.L.present (hist u n w x s)

def bitAt (x : ℤ) (w : Sample b) (s : Time) :=
  (layer u n).L.rand (hist u n w x s)

structure Harvest (work : Work b.plan n x a) where
  dates : Seven.Interval
  choose : Selector (filtration (b.q+1)) dates Time
  fits : ∀ w, region (choose.choose w).2 ⊆ region (future b.plan (n+1) x a)
  copy : ∀ w, w ∈ starts m → reliable u m n w → w ∉ hitWork b n work.locations →
    ∀ r s, guarded u m (n+1) x a w r s →
    ∃ t v z, choose.choose w = (.test t,future b.plan n x t) ∧
      guarded u m n x t w v z ∧ bitAt u (n+1) x w s = bitAt u n x w z

/-- A guarded upper output of either
value implies a win of the chosen test
or a lower hit. No conditioning on the
absence of damage is used. -/
theorem harvest_paid (p : randomPaid u m n) (h : StepClean u m)
    (g : Work b.plan n x a) (f : Harvest u m n x a g) (j : Bool) :
    covers m.matrix (region (future b.plan (n+1) x a))
      (compEvent u m (n+1) (.rand j) x a) (price m (n+1)) := by
  have k := one_choice f.choose (single_coin u m n x p j) f.fits
  refine Seven.monotone (Seven.either k (work_paid m n x a g))
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl) ?_ (next_price m n).le
  rintro w ⟨init,clean,r,s,pair,present,coin⟩
  by_cases a₀ : w ∈ hitWork b n g.locations
  · exact Or.inr a₀
  obtain ⟨t,v,z,act,⟨a₁,a₂,a₃⟩,d⟩ :=
    f.copy w init (deterministic u m h init n) a₀ r s ⟨clean,pair,present⟩
  exact Or.inl ⟨t,act,init,a₁,v,z,a₂,a₃,d.symm.trans coin⟩

end
end Gacs.Paper.SelfOrg
