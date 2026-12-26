module

public import Gacs.Paper.S17.FenceFront
public import Gacs.Paper.S17.SupportView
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

/-! §17.2. Reduce control of the original exterior rows to their two actual faces next to the injury. -/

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
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- Exterior positions are tested ordinary pitches. The two
facing pitches are counted even if the opening is empty. -/
def flank (r : Rims j.s) (k : ℕ) :=
  k < j.s.Q ∧ (k < r.L ∨ r.R ≤ k)
def lip (r : Rims j.s) (k : ℕ) :=
  flank (j:=j) r k ∧ (k+1=r.L ∨ k=r.R)

/-- A protected position away from both lips has every
interior neighbor in the same exterior row. -/
theorem companion {d : Bool} (g : flank (j:=j) r k) (fixed : ¬lip (j:=j) r k)
    (inner : (k:ℤ) ≠ endAddr j.s d) :
    ∃ n, flank (j:=j) r n ∧ near j.A (Nineteen.place j.s e.y k) d =
      Nineteen.place j.s e.y n := by
  have cut := r.le
  unfold lip flank at fixed
  unfold flank at g
  cases d
  · change (k:ℤ) ≠ 0 at inner
    cases k
    · omega
    rename_i k
    exact ⟨k,⟨by omega,by omega⟩,(j.pitch_next _ k).2⟩
  change (k:ℤ) ≠ (j.s.Q:ℤ)-1 at inner
  exact ⟨k+1,⟨by omega,by omega⟩,(j.pitch_next _ k).1⟩

/-- The old pieces remain present with an age before the
final cut. No phase, directional or load assumption occurs. -/
def planted (e : j.RecoveryWindow) (r : Rims j.s) (a t : Time) :=
  ∀ k, flank (j:=j) r k → ∀ u ∈ Set.Icc a t, e.durable k u

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The column tests for the protected piece are valid at
every earlier observation and at its current endpoint. -/
theorem standing (cover : e.contained r) (g : flank (j:=j) r k)
    (h : t ∈ Set.Icc a e.v) (seen : e.planted r a t) :
    MemberRun j.A (Nineteen.place j.s e.y k) a t :=
  ⟨j.ground,h.1,fun _ date => (seen _ g _ date).1,fun _ date =>
    q.tested g.1 (cover _ g.1 g.2).2.1 date.1 (date.2.trans h.2)⟩
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
