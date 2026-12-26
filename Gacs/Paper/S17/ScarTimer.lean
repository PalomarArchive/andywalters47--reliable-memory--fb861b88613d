module

public import Gacs.Paper.S17.ScarAge
public import Gacs.Paper.S17.LossChoice
public import Gacs.Paper.S17.DoomStone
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

/-! §17.2. A tested old pitch starts with the entire two-part Die counter, whatever its mark. -/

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

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- Outside the Δ-pitch scar, the actual cell is tested from
the beginning of the landing through the disputed dwell. -/
theorem tested (on : k < j.s.Q) (ok : ¬e.scar k) (l : a ≤ t) (u : t ≤ e.v) :
    guard j.M j.h (Nineteen.place j.s e.y k) t true :=
  e.outside_scar on (q.land.starts.trans (q.land.near.ge.trans (add_le_add_left l _))) u ok

/-- The landing includes the full interval needed to price the
last active call even when the incident overlaps the capture. -/
theorem live (on : k < j.s.Q) (ok : ¬e.scar k) :
    MemberRun j.A (Nineteen.place j.s e.y k) a b :=
  ⟨j.ground,le_self_add.trans q.land.near.le,
    fun _ g => ((q.land.base _ g).1.2.2 k on).2,
    fun _ g => q.tested on ok g.1
      (g.2.trans (q.land.drySide.le.trans (le_self_add.trans q.room.le)))⟩

/-- At the last observation before damage, the full supported
row resets the entire death budget. A malicious higher port
can alter Decaying but cannot spend the death clock here. -/
theorem timer (on : k < j.s.Q) (ok : ¬e.scar k) :
    j.dieLeft (Nineteen.place j.s e.y k) b = 264 := by
  let y := Nineteen.place j.s e.y k
  have h := q.live on ok
  obtain ⟨u,au,ub,_,read⟩ := h.latest q.land.near.le
  have date : u ∈ Set.Icc a b := ⟨au,ub.le⟩
  have links := j.whole_readOn on (q.land.base _ date).1 (h.tests u date)
  have m : (j.readControl y u).center.2.kind = .member := h.live _ date
  have n : (j.cell (j.h y b)).2.kind = .member := h.live _ ⟨h.first,le_rfl⟩
  have f := j.physical (atTime j.h u) y (j.h y b) read
  apply reset_paid f m n
  rintro ⟨r,_,no,openEdge⟩
  rcases links.2 r with endc|peer
  · exact openEdge (.inl ⟨m,endc⟩)
  exact no peer.1

/-- On a normal landing, a small reserve at either end of the
doomed range is possible only near age zero. -/
theorem low_doom (on : k < j.s.Q) {n : ℕ} (space : n ≤ j.s.Q)
    (small : doomRoom (stateRow j.r j.h e.y b k) < n) :
    (stateRow j.r j.h e.y b k).doomed = true ∧
      (stateRow j.r j.h e.y b k).age.on < n := by
  have here : b ∈ Set.Icc a b := ⟨le_self_add.trans q.land.near.le,le_rfl⟩
  have age := q.initial_age here on
  have soft : serene (stateRow j.r j.h e.y b k) := ((q.land.base b here).1.2.2 k on).1.2
  let w := stateRow j.r j.h e.y b k
  change (if w.doomed then min j.s.Q (min w.age.val (j.s.U-2*j.s.Q-w.age.val))
    else j.s.Q) < n at small
  change w.age.on + 5*j.s.Q < j.s.U at age
  by_cases mark : w.doomed = true
  · rcases soft with still|⟨_,off⟩
    · have same : w.age.on = w.age.val := on_still still _
      rw [ite_eq_left mark] at small
      exact ⟨mark,show w.age.on < n by omega⟩
    exact (Bool.false_ne_true (off.symm.trans mark)).elim
  rw [ite_eq_right mark] at small
  exact False.elim (space.not_gt small)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
