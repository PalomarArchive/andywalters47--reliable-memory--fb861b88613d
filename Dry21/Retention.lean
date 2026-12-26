module

public import Dry21.Pair
public import Gacs.Paper.S20.Before

/-! §19.5. Every covered observation from the last strict capture up
to the birth has that capture's word. Equality in the two-period
bound is allowed. The structural lookback remains strict. -/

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

variable {j : Stage p e}

theorem DryPair.read (pair : j.DryPair o a v u w)
    (span : a+2*j.s.next.high = v)
    (wt : w ≤ t) (tv : t < v) (clear : ¬marked j.s j.L j.h o t)
    (safe : unobstructed j.r j.h o t) :
    decoded j.r j.h o t = fromRow j.r j.h o w := by
  obtain ⟨z,_,zt,near,stamp⟩ := pair.link t ⟨pair.order.le.trans wt,tv.le⟩
  obtain ⟨i,rfl⟩ := grid_candidate _ _ _ j.gridline stamp
  have existsLast : (choices j.r j.h o ⌊t⌋₊).Nonempty :=
    ⟨i,(in_choices ..).mpr ⟨zt,near,stamp⟩⟩
  let q : Time := ((choices j.r j.h o ⌊t⌋₊).max' existsLast : ℕ)
  have pick : Nineteen.last j.r j.h o q t :=
    Nineteen.latest _ _ _ j.gridline t existsLast
  have wq : w ≤ q := le_of_not_gt fun h => pick.2.2.2 w h wt pair.second.1
  have aw : a ≤ w := (le_self_add.trans pair.early).trans pair.order.le
  have keep : q ≤ w+2*j.s.next.high :=
    pick.1.trans (tv.le.trans (span.ge.trans (add_le_add_left aw _)))
  have dates := pair.link.start_at pair.order.le pair.second.1
  have word : currentWord j.r j.h o w q := by
    refine ⟨⟨pair.second,wq,keep,fun z d =>
      dates z ⟨d.1,d.2.trans (pick.1.trans tv.le)⟩⟩,?_⟩
    intro z wz other
    exact pair.final z wz ((other.2.1.trans pick.1).trans_lt tv) other.1
  exact (Nineteen.at_last j.r j.h j.gridline pick clear safe).trans
    ((retained_at j.gridline word).trans (Nineteen.raw_at j.r j.h j.gridline pair.second).symm)

end Stage
end
end Gacs.Paper.Frontier

