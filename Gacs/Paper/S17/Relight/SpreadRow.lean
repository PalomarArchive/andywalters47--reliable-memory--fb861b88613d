module

public import Gacs.Paper.S17.Relight.SpreadReach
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

/-! §17.2. Address the whole row at once and hold every real contact. -/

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


/-- Scattered survivors suffice for every pitch and every shared
edge. The proof never assumes that unaddressed occupants were
healthy, reachable, aligned or absent. -/
theorem StripOn.row (h : StripOn j e.y a b) (f : funded j.s)
    (supply : cover j e.y a n) (ready : finish j a n ≤ t)
    (last : t ≤ b) : addressed j.A e.y t := by
  let v₀ := Slow.date j a n
  have start : a ≤ v₀ := le_self_add
  have first : v₀ ≤ t := le_self_add.trans (le_self_add.trans ready)
  have date : v₀ ∈ Set.Icc a b := ⟨start,first.trans last⟩
  have arrived (k) (on : k < j.s.Q) : here j e.y k v₀ := by
    obtain ⟨m,grid,seed,l,r⟩ := supply k on
    exact h.toDistance f n date.2 on grid seed l r
  have full : e.occupied v₀ b := fun k on => h.run on date (arrived k on)
  have placed k (on : k < j.s.Q) :
      (Seventeen.row j.A e.y t k).kind = .member ∧ (Seventeen.row j.A e.y t k).addr.val = (k:ℤ) :=
    h.stable f on date (arrived k on) ⟨first,last⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,placed⟩
  · intro k on
    simp [(placed _ on).1,Kind.live]
  · intro k on
    have ll := Nat.lt_of_succ_lt on
    have col := full k ll
    obtain ⟨z,d,hit⟩ := Slow.contact_in (dir:=true) ((h.safe k ll).narrow start le_rfl)
      col (u:=v₀+41*j.s.high) le_self_add (ready.trans last)
      (fun u c => (h.stable f ll date (arrived k ll)
        (t:=u) ⟨le_self_add.trans c.1,c.2.trans (ready.trans last)⟩).facing (dir:=true) ll on)
    unfold contact at hit
    rw [forward_site] at hit
    exact full.lock f on d.1 (d.2.trans ready) last hit
  intro k on
  rw [Twelve.index,(placed k on).2,Int.emod_eq_of_lt (by omega) (by omega)]

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
