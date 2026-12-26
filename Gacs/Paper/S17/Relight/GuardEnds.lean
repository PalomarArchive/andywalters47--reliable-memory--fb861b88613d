module

public import Gacs.Paper.S17.Relight.RimPeriod
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. An unstruck tip is always early at the first opportunity to read the repaired colony. Use the intact wing up to that date. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}


namespace Urgent
variable (q : e.Urgent i v a b)
include q


theorem tipEarly (f : funded j.s) (on : k < j.s.Q)
    (tip : k = 0 ∨ k+1 = j.s.Q) (ok : ¬e.scar k)
    (time : t ∈ Set.Icc v (v+109*j.s.high)) :
    (stateRow j.r j.h e.y t k).age.on+j.s.Q < j.s.U-1 := by
  have size := q.core.size
  have wing : e.wing k := by
    refine ⟨on,?_,?_⟩
    · intro edge l h
      unfold center at edge
      rwa [show l = k by omega]
    · intro edge l valid h
      unfold center at edge
      rwa [show l = k by omega]
  have first := (q.live on ok).first
  have stop : v+109*j.s.high ≤ e.v := le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le
  have run := (q.holdsOutside on ok).during first (q.land.drySide.le.trans time.1) time.2
  have short : t ≤ b+100000*j.s.high := by
    have price := time.2.trans (add_le_add_left q.land.room _)
    rw [add_assoc,← add_mul] at price
    exact price.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have bound := q.wing_sum f wing run (time.2.trans stop) short (by
    intro n g w h
    exact q.wings f g ⟨h.1,h.2.le.trans (time.2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))⟩)
  have age := q.initial_age ⟨first,le_rfl⟩ on
  omega

theorem untouchedPair (f : funded j.s) (g : k+1 < j.s.Q) (l : ¬e.scar k) (r : ¬e.scar (k+1))
    (time : t ∈ Set.Icc v (v+109*j.s.high)) : joint j.A e.y t k := by
  have ab := (q.live g r).first
  have atime := ab.trans (q.land.drySide.le.trans time.1)
  have left := (q.holdsOutside (by omega) l).until atime time.2
  have right := (q.holdsOutside g r).until atime time.2
  have link := q.bond (k:=k) (t:=t) (r:=true) f (by omega) left
    (by rw [(j.pitch_next _ k).1]; exact right) (by
      change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = (j.s.Q:ℤ)-1
      have qsize : j.s.Q = (p.lev j.n).Q := rfl
      rw [index,q.still_at f (by omega) left,Int.emod_eq_of_lt (by omega) (by omega)]
      omega)
  rw [Gap15.neighborsAt,(j.pitch_next _ k).1] at link
  exact link
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
