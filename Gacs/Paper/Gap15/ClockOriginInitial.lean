module

public import Gacs.Paper.Gap15.ClockOriginShield

/-! G · §19.5 → §20.2. In the first 39 dwells a missing restart forces failure of a member guard. Complete initial membership and the surviving interior clock pay every other premise of row induction. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


theorem launchRow (f : Gap15.funded j.s)
    (cost : 3*j.s.high ≤ w) (fresh : e.freshRow w)
    (core : Core j.s k) (kept : e.shielded w k)
    (span : t ≤ w+62000000*j.s.high) (safe : j.pitchGuard e.y (seedAt j.s w) t) :
    ∀ q ∈ Set.Icc (seedAt j.s w) t, members j.r j.h e.y q := by
  have seed : j.warmRow e.y (seedAt j.s w) t :=
    fun z h a => (fresh _ ⟨h.1,a.le.trans (seed_date cost).le⟩).1
  have low : ∀ z ∈ Set.Ico (seedAt j.s w) t, j.belowAt e.y k z := by
    intro z h
    rcases le_total z w with l|l
    · have r := fresh z ⟨h.1,l⟩
      exact core.early r.1 r.2
    exact (kept z ⟨l,h.2.le.trans span⟩).2.early
  exact fun _ => j.whole_until f core.inner seed safe low

theorem launchBad (f : Gap15.funded j.s) (cost : 3*j.s.high ≤ w)
    (fresh : e.freshRow w) (core : Core j.s k) (kept : e.shielded w k)
    (jump : w ≤ u) (span : u ≤ w+36*j.s.high)
    (stop : w+62000000*j.s.high ≤ e.v) (lost : ¬e.restored w u) :
    ¬j.pitchGuard e.y (seedAt j.s w) (u+3*j.s.high) := by
  intro clean
  have bound : u+3*j.s.high ≤ w+61000000*j.s.high := by
    apply (add_le_add span le_rfl).trans
    rw [add_assoc,←add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have stop' := bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by norm_num : (61000000:Time) ≤ 62000000) zero_le))
  have eq : u+j.s.high+2*j.s.high = u+3*j.s.high := by ring
  have start : seedAt j.s w ≤ w := le_self_add.trans (seed_date cost).le
  have rows := e.launchRow f cost fresh core kept stop' clean
  refine lost ⟨u+j.s.high,le_rfl,(le_self_add.trans eq.le).trans bound,
    eq.le.trans (stop'.trans stop),?_⟩
  intro t g h
  exact rows _ ⟨start.trans (jump.trans (le_self_add.trans g.1)),h.le.trans eq.le⟩

end Stage.Pending

end
end Gacs.Paper.Frontier
