module

public import Zero22.Pin
public import Gacs.Paper.S17.ScarRims
public import Gacs.Paper.S17.Relight.BandOutside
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

/-! Every nonempty outer flank has a complete rear of 21 pitches.
The opening itself can touch either physical end. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {r : Rims j.s} {i k m : ℕ} {v a b t : Time} {dir : Bool}

def rearRoom (r : Rims j.s) : Prop :=
  (r.L = 0 ∨ 22 ≤ r.L) ∧ (r.R = j.s.Q ∨ r.R + 22 ≤ j.s.Q)

/-- The ordinary choice of rims retains the size of each surviving
flank as well as the upper bounds on the opening. -/
theorem clear_rims (size : 100000000000 ≤ j.s.Q)
    (active : ∃ k < j.s.Q, e.scar k) :
    ∃ r : Rims j.s, e.nearClear r ∧ rearRoom (j:=j) r := by
  obtain ⟨l,r,lr,rq,small,sub⟩ := scar_interval active
  let start := if l ≤ delta then 0 else min l (j.s.Q-(delta+1))
  let stop := if j.s.Q ≤ r+delta then j.s.Q else max r (delta+1)
  have bound : start ≤ l ∧ r ≤ stop ∧ stop ≤ j.s.Q ∧ stop-start ≤ 2*delta ∧
      (0 < start → stop < j.s.Q → stop-start ≤ delta) := by
    unfold start stop
    unfold delta at *
    split_ifs <;> omega
  refine ⟨⟨start,stop,by omega,bound.2.2.1,bound.2.2.2.1,bound.2.2.2.2⟩,?_,?_⟩
  · intro k g out h
    change k < start ∨ stop ≤ k at out
    have := sub k g h
    omega
  change (start = 0 ∨ 22 ≤ start) ∧ (stop = j.s.Q ∨ stop+22 ≤ j.s.Q)
  unfold start stop delta
  split_ifs <;> omega

/-- Record the one rear needed for a particular physical direction. -/
def openLip (r : Rims j.s) (k : ℕ) (dir : Bool) : Prop :=
  if dir then 22 ≤ r.L ∧ k+1=r.L else r.R+22 ≤ j.s.Q ∧ k=r.R

theorem openLip.ext (edge : openLip (j:=j) r k dir) (short : m ≤ delta) :
    flank (j:=j) r (behind k dir m) := by
  have cut := r.le
  have cap := r.inside
  change m ≤ 21 at short
  cases dir <;> simp [openLip,flank,behind] at edge ⊢ <;> omega

theorem openLip.port (edge : openLip (j:=j) r k dir) (short : m < delta) :
    ((behind k dir m:ℕ):ℤ) ≠ endAddr j.s (!dir) ∧
    near j.A (Nineteen.place j.s e.y (behind k dir m)) (!dir) =
      Nineteen.place j.s e.y (behind k dir (m+1)) := by
  have cut := r.le
  change m < 21 at short
  cases dir
  · simp [openLip,behind,endAddr] at edge ⊢
    exact ⟨by omega,(j.pitch_next _ _).1⟩
  simp [openLip,behind,endAddr] at edge ⊢
  have eq : k-m = k-(m+1)+1 := by omega
  refine ⟨by omega,?_⟩
  rw [eq]
  exact (j.pitch_next _ _).2

/-- Unless the rear has reached the end of the colony, its next pitch is on the same flank. -/
theorem openLip.far (edge : openLip (j:=j) r k dir) (short : m ≤ delta)
    (more : if dir then m < k else k+m+1 < j.s.Q) :
    flank (j:=j) r (behind k dir (m+1)) ∧
    near j.A (Nineteen.place j.s e.y (behind k dir m)) (!dir) =
      Nineteen.place j.s e.y (behind k dir (m+1)) := by
  have cut := r.le
  have cap := r.inside
  change m ≤ 21 at short
  cases dir
  · simp [openLip,behind,flank] at edge more ⊢
    exact ⟨by omega,(j.pitch_next _ _).1⟩
  simp [openLip,behind,flank] at edge more ⊢
  have eq : k-m = k-(m+1)+1 := by omega
  refine ⟨by omega,?_⟩
  rw [eq]
  exact (j.pitch_next _ _).2

/-- Only the physical role is retained. In particular no age estimate
or common-clock hypothesis is built into this induction. -/
def heldFlanks (e : j.RecoveryWindow) (r : Rims j.s) (a t : Time) : Prop :=
  ∀ k, flank (j:=j) r k → ∀ u ∈ Set.Icc a t,
    member j.A (Nineteen.place j.s e.y k) u

theorem Urgent.flank_run (q : e.Urgent i v a b) (cover : e.nearClear r)
    (g : flank (j:=j) r k) (h : t ∈ Set.Icc a e.v) (seen : e.heldFlanks r a t) :
    MemberRun j.A (Nineteen.place j.s e.y k) a t :=
  ⟨j.ground,h.1,fun _ date => seen _ g _ date,fun _ date =>
    q.tested g.1 (cover _ g.1 g.2) date.1 (date.2.trans h.2)⟩

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
