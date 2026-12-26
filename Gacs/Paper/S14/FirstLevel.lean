module

public import Gacs.Paper.S14.Unit
public import Gacs.Paper.S11.Latent

/-! At the actual bottom level all vacancies are
Bad. Distinguish it from Unit's test for a unit
medium admitting a clean default vacant letter. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {q : ℕ} {Tr : Seven.MarkedRule q} (m : Seven.timeMark Tr)
    (sleep : Set (Strong.Word (q+1))) (fit : Strong.Word (q+1) → Strong.Word (q+1) → Prop) (f : Eleven.Layout) {η : ℝ}
    (e : 0 < η) (z : η ≤ Eleven.threshold f.R)


/-- The default vacancy used by 10.17 is flagged.
At this level the unit-body argument requiring a
clean vacant letter cannot be applied. -/
theorem flagged_vac : (Eleven.firstRobust sleep fit m f e z).L.vacancy.vac ∈ (Eleven.firstRobust sleep fit m f e z).L.bad := rfl

/-- On the actual bottom alphabet the clean
rectangle of 14.7 alone implies constant occupation
throughout J. This is stronger than a creation claim
and does not use any birth assumption. -/
theorem first_occupied {a : Time} {x : ℤ} {h : History ℤ (Ten.Base q)}
    (g : creationClear (Eleven.firstRobust sleep fit m f e z) h x a) :
    ∀ b, a < b → b ≤ a+36*(Eleven.firstRobust sleep fit m f e z).P.upper → (Eleven.firstRobust sleep fit m f e z).L.present (h x b) := by
  intro b l u
  have d := (Eleven.firstRobust sleep fit m f e z).width
  have j : a+tau p₀ (Eleven.firstRobust sleep fit m f e z).P.upper+13*(Eleven.firstRobust sleep fit m f e z).P.upper = a+36*(Eleven.firstRobust sleep fit m f e z).P.upper := by
    norm_num [tau,p₀]; ring
  exact g _ l (u.trans_eq j.symm) x (by omega) (by omega)

end
end Gacs.Paper.Fourteen
