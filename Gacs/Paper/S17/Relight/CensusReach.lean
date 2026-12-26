module

public import Gacs.Paper.S17.Relight.CensusCount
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

/-! §17.2. From the local count to physical spacing and retention. -/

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



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


/-- Both actual endpoints and one seed in each 35-pitch interval
give the required radius, even if the losses are scattered. -/
theorem density (q : e.Urgent i v a b) (f : funded j.s)
    (hit : ∃ k < j.s.Q, e.scar k) (bill : ¬exposure e v a) :
    cover j e.y (start j v) 17 := by
  intro k on
  have tip (m) (valid : m < j.s.Q) (end₀ : outer j.s m) :=
    (survivor q f valid (fun h => bill (.inl ⟨m,valid,end₀,.inl h⟩))
      (fun h => bill (.inl ⟨m,valid,end₀,.inr h⟩))).2
  by_cases left : k ≤ 17
  · exact ⟨0,by omega,tip 0 (by omega) (.inl rfl),by omega,by omega⟩
  by_cases right : j.s.Q ≤ k+18
  · exact ⟨j.s.Q-1,by omega,tip _ (by omega) (.inr (by omega)),by omega,by omega⟩
  have small : ¬cluster e v a := fun x => bill (.inr (.inl x))
  obtain ⟨m,close,safe,live⟩ := one_left (n:=k-17) hit small (by omega)
  obtain ⟨l,h⟩ := Finset.mem_Ico.mp close
  exact ⟨m,by omega,(survivor q f (by omega) safe live).2,by omega,by omega⟩

/-- A once-addressed pitch stays live unless there is a first
physical departure, even if it was not a seed at clearance. -/
theorem afterLoss (bill : ¬late e v) :
    keep j e.y (start j v) (last j v) := by
  intro k on u time seed t when₀
  by_contra loss
  obtain ⟨w,uw,wt,sw,off,old⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
    (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right
    j.ground.regular.finite when₀.1 seed.1 loss
  exact bill ⟨k,on,u,time,seed,w,⟨uw,wt.trans when₀.2⟩,sw,off,
    fun _ p => old _ p.1 p.2⟩

theorem holding (bill : ¬exposure e v a) :
    keep j e.y (start j v) (last j v) :=
  afterLoss (fun h => bill (.inr (.inr h)))

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
