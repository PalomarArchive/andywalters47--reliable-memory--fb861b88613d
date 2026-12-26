module

public import Mine.EndRoots
public import Bind22.Tense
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i k m n : ℕ}
  {a b c g o s t u v w : Time}

structure WornAt_w (e : j.RecoveryWindow) (r : Rims j.s) (v s g c b o : Time) (k : ℕ) : Prop where
  base : v+51190*j.s.high ≤ s
  long : s+2000*j.s.high ≤ o
  worn : e.Worn r s g c b o k
  falls : e.falls k s o
  least : ∀ n z, r.L ≤ n → n < r.R → e.falls n s z → o ≤ z
  dry : ∀ z ∈ Set.Icc c g, ∀ k, r.L ≤ k → k < r.R → ¬e.torn k z

theorem WornAt_w.near (h : e.WornAt_w r v s g c b o k) : o ≤ c+1401*j.s.high :=
  h.worn.short.le.trans (le_of_eq (by rw [←h.worn.long]; ring))

theorem WornAt_w.order {s' g' c' b' o' : Time} {k' : ℕ} (h : e.WornAt_w r v s g c b o k)
    (h' : e.WornAt_w r v s' g' c' b' o' k') (lt : o < o') : o ≤ c' := by
  rcases le_or_gt o s' with early|late
  · exact early.trans h'.worn.after
  obtain ⟨sw,gone,z,_,zo,old⟩ := h.falls
  exact absurd (h'.least k o h.worn.lo h.worn.hi ⟨sw,gone,max z s',le_max_right _ _,max_lt zo late,
    fun u hu => old u ⟨(le_max_left _ _).trans hu.1,hu.2⟩⟩) (not_le.mpr lt)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
