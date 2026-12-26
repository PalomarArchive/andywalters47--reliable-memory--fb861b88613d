module

public import Gacs.Paper.S17.ScarRims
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

/-! §17.2. Produce the two actual surviving sides of the damaged colony. -/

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

/-- A fresh strike could encounter a stale pin before the clearing
period has elapsed. The only remaining alarm is an actual low
doomed member with a residual thaw of at most 65 calls. -/
def alarm (e : j.RecoveryWindow) (v b : Time) (k : ℕ) :=
  v < e.u+2834*j.s.high ∧ e.shielded k ∧ ¬e.wing k ∧
    (stateRow j.r j.h e.y b k).doomed = true ∧
    (stateRow j.r j.h e.y b k).age.on < 243 ∧
    (stateRow j.r j.h e.y b k).frozen.val ≠ 0 ∧
    (j.cell (j.h (Nineteen.place j.s e.y k) b)).2.thawWait.val ≤ 65

/-- Actual occupied sides of the body. The incident window need
not be empty, and no claim is made about a pair crossing it. -/
structure Flanks (e : j.RecoveryWindow) (a v : Time) (r : Rims j.s) : Prop where
  covers : e.contained r
  life : ∀ k < j.s.Q, k < r.L ∨ r.R ≤ k →
    MemberRun j.A (Nineteen.place j.s e.y k) a (v+22*j.s.high)
  tag : ∀ k < j.s.Q, k < r.L ∨ r.R ≤ k → ∀ t ∈ Set.Icc a (v+22*j.s.high),
    (stateRow j.r j.h e.y t k).addr.val = (k:ℤ)
  edge : ∀ k, k+1 < j.s.Q → k+1 < r.L ∨ r.R ≤ k →
    ∀ t ∈ Set.Icc a (v+22*j.s.high), joint j.A e.y t k

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Every selected shoulder is kept through both post-hit
observations unless a genuine old alarm is identified. -/
theorem across (f : funded j.s) (g : e.shielded k) (off : ¬e.alarm v b k) :
    MemberRun j.A (Nineteen.place j.s e.y k) a (v+22*j.s.high) := by
  rcases le_or_gt (e.u+2834*j.s.high) v with long|soon
  · exact q.protected_column f long g
  have old := q.live g.1 g.2.1
  have stop : v+22*j.s.high ≤ e.v := le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le
  refine ⟨j.ground,(old.first.trans q.land.drySide.le).trans le_self_add,?_,
    fun _ h => q.tested g.1 g.2.1 h.1 (h.2.trans stop)⟩
  intro t h
  rcases le_total t b with early|later
  · exact old.live t ⟨h.1,early⟩
  by_contra loss
  apply off
  exact ⟨soon,g,(fun wing => loss (q.wings f wing ⟨h.1,h.2.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)⟩).1),
    q.hidden_pin g.1 g.2.1 later h.2 loss⟩

/-- Assign a real Δ or 2Δ damage window and prove membership,
addresses and bonds on its two complementary segments. -/
theorem flanks (f : funded j.s) (active : ∃ k < j.s.Q, e.scar k)
    (off : ∀ k, ¬e.alarm v b k) : ∃ r, e.Flanks a v r := by
  obtain ⟨r,cover⟩ := select_rims q.core.size active
  have life (k : ℕ) (g : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k) :=
    q.across f (cover k g out) (off k)
  have id (k : ℕ) (g : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k)
      (t : Time) (h : t ∈ Set.Icc a (v+22*j.s.high)) :=
    q.still_at f g ((life k g out).until h.1 h.2)
  refine ⟨r,cover,life,id,?_⟩
  intro k g out t h
  have left := life k (by omega) (by omega)
  have right := life (k+1) g (by omega)
  have link := q.bond (k:=k) (t:=t) (r:=true) f (by omega) (left.until h.1 h.2)
    (by rw [(j.pitch_next _ k).1]; exact right.until h.1 h.2) (by
      change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = (j.s.Q:ℤ)-1
      have qsize : j.s.Q = (p.lev j.n).Q := rfl
      rw [index,id k (by omega) (by omega) t h,Int.emod_eq_of_lt (by omega) (by omega)]
      omega)
  rw [Gap15.neighborsAt,(j.pitch_next _ k).1] at link
  exact link
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
