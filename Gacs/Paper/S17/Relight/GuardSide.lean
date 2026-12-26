module

public import Gacs.Paper.S17.Relight.GuardRun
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

/-! §17.2 → §20.2. The two old shoulders exist for every
admitted damaged incident, even a strike at the capture. A
low doomed cell with a short residual thaw is covered. Only
positions in the actual damage support are excluded. -/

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

theorem holdsOutside (on : k < j.s.Q) (ok : ¬e.scar k) :
    MemberRun j.A (Nineteen.place j.s e.y k) a (v+109*j.s.high) := by
  have old := q.live on ok
  have stop : v+109*j.s.high ≤ e.v := le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le
  refine ⟨j.ground,(old.first.trans q.land.drySide.le).trans le_self_add,?_,
    fun _ h => q.tested on ok h.1 (h.2.trans stop)⟩
  intro t h
  rcases le_total t b with early|later
  · exact old.live t ⟨h.1,early⟩
  by_contra loss
  exact loss (q.no_loss on ok later (h.2.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)))

theorem bothFlanks (f : funded j.s) (active : ∃ k < j.s.Q, e.scar k)
    : ∃ r, e.Flanks a v r := by
  obtain ⟨r,cover⟩ := select_rims q.core.size active
  have life (k : ℕ) (g : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k) :=
    q.holdsOutside g (cover k g out).2.1
  have id (k : ℕ) (g : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k)
      (t : Time) (h : t ∈ Set.Icc a (v+109*j.s.high)) :=
    q.still_at f g ((life k g out).until h.1 h.2)
  have cut : v+22*j.s.high ≤ v+109*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have start : a ≤ v+22*j.s.high := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans le_self_add))
  refine ⟨r,cover,fun k g o => (life k g o).until start cut,fun k g o t h => id k g o t ⟨h.1,h.2.trans cut⟩,?_⟩
  intro k g out t h
  have hz : t ∈ Set.Icc a (v+109*j.s.high) := ⟨h.1,h.2.trans cut⟩
  have left := life k (by omega) (by omega)
  have right := life (k+1) g (by omega)
  have link := q.bond (k:=k) (t:=t) (r:=true) f (by omega) (left.until hz.1 hz.2)
    (by rw [(j.pitch_next _ k).1]; exact right.until hz.1 hz.2) (by
      change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = (j.s.Q:ℤ)-1
      have qsize : j.s.Q = (p.lev j.n).Q := rfl
      rw [index,id k (by omega) (by omega) t hz,Int.emod_eq_of_lt (by omega) (by omega)]
      omega)
  rw [Gap15.neighborsAt,(j.pitch_next _ k).1] at link
  exact link
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
