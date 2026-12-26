module

public import Gacs.Paper.Amplifier.Funding
public import Gacs.Paper.Amplifier.Fresh
public import Gacs.Paper.Lift21.Lift

/-! Consumer E for C. The transfer
cost of Lemma 21.12 uses the unchanged
projection. The computation bridge uses
only clean copies in the fixed inner
area and the actual lower switch pair. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Seven (Selector filtration region)
variable {b : Bottom} {c : ℝ} (u : Orbit b) (m : Trial b c)
    (n : ℕ) (x : ℤ) (a : Time)

structure Randomize where
  dates : Seven.Interval
  choose : Selector (filtration (b.q+1)) dates Time
  fits : ∀ w, region (choose.choose w).2 ⊆ region (future b.plan (n+1) x a)
  copy : ∀ w, w ∈ starts m → reliable u m n w → freshCore b n x a w →
    ∀ r s, guarded u m (n+1) x a w r s →
    ∃ t v z, choose.choose w = (.test t,future b.plan n x t) ∧
      guarded u m n x t w v z ∧ bitAt u (n+1) x w s = bitAt u n x w z

def Copies := ∀ i y d, Nonempty (Randomize u m i y d)

/-- The only uncovered source of error
in the stipulated clean copy is paid by
the fixed work patch, within the actual
upper support and the §11 allowance. -/
theorem copies_pay (h : Copies u m) : Sources u m := by
  intro j y d
  obtain ⟨k⟩ := h j y d
  exact ⟨patch b.plan j y d,⟨k.dates,k.choose,k.fits,
    fun w a₀ g l => k.copy w a₀ g (fresh_core j y d l)⟩⟩

def LocalSteps (u : Orbit b) (c : ℝ) :=
  ∀ m : Trial b c, StepClean u m ∧ Copies u m ∧ Preserves u m ∧
    (Funded u m → Lift21.TransferCost m (shown u))

/-- The one-hole transfer estimate, §20
checks and predictable copying, together
with the two tile laws, suffice on each
orbit to conclude the original assertion.
FRESH supplied Lift21.organization. -/
theorem target_of_local (h : ∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Ready g.plan ∧ ∃ v : Orbit g, LocalSteps v d) : SelfOrg.WideTarget := by
  apply target_of_amplifier
  intro d k
  obtain ⟨g,l,v,s⟩ := h d k
  refine ⟨g,l,v,?_⟩
  intro r
  obtain ⟨a₀,o,w,f⟩ := s r
  exact ⟨a₀,copies_pay v r o,w,fun p => Lift21.organization r (shown v) k l (f p)⟩

end
end Gacs.Paper.SelfOrg
