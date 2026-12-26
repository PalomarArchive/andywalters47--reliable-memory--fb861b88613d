module

public import Dry21.Pair
public import Gacs.Paper.S20.Before

/-! §19.5. Every covered observation from the last strict capture up
to the birth has that capture's word. The structural lookback remains strict. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

theorem read_recent {j : Stage p e}
    (stamp₀ : captures j.r j.h o w)
    (dates : linkedDates j.r j.h o w v)
    (final : ∀ z, w < z → z < v → ¬captures j.r j.h o z)
    (recent : v ≤ w+j.s.next.high)
    (wt : w ≤ t) (tv : t < v) (clear : ¬marked j.s j.L j.h o t)
    (safe : unobstructed j.r j.h o t) :
    decoded j.r j.h o t = fromRow j.r j.h o w := by
  obtain ⟨z,_,zt,near,stamp⟩ := dates t ⟨wt,tv.le⟩
  obtain ⟨i,rfl⟩ := grid_candidate _ _ _ j.gridline stamp
  have existsLast : (choices j.r j.h o ⌊t⌋₊).Nonempty :=
    ⟨i,(in_choices ..).mpr ⟨zt,near,stamp⟩⟩
  let q : Time := ((choices j.r j.h o ⌊t⌋₊).max' existsLast : ℕ)
  have pick : Nineteen.last j.r j.h o q t :=
    Nineteen.latest _ _ _ j.gridline t existsLast
  have wq : w ≤ q := le_of_not_gt fun h => pick.2.2.2 w h wt stamp₀.1
  have keep : q ≤ w+2*j.s.next.high := by
    rw [two_mul,← add_assoc]
    exact (pick.1.trans (tv.le.trans recent)).trans le_self_add
  have word : currentWord j.r j.h o w q := by
    refine ⟨⟨stamp₀,wq,keep,fun z d =>
      dates z ⟨d.1,d.2.trans (pick.1.trans tv.le)⟩⟩,?_⟩
    intro z wz other
    exact final z wz ((other.2.1.trans pick.1).trans_lt tv) other.1
  exact (Nineteen.at_last j.r j.h j.gridline pick clear safe).trans
    ((retained_at j.gridline word).trans (Nineteen.raw_at j.r j.h j.gridline stamp₀).symm)

end Stage
end
end Gacs.Paper.Frontier

