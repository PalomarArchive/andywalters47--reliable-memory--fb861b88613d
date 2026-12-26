module

public import Gacs.Paper.S17.Relight.SlowBoth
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

/-! §17.2. The last contacts can all be charged over the same interval. -/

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



namespace Slow
variable {r : Rims j.s} {u w z : Time} {dir : Bool}


def completeAt (j : Stage p d) (a : Time) :=
  date j a 11 + 41*j.s.high + 3200300*j.s.high

theorem charged (j : Stage p d) (u : Time) :
    completeAt j (purged j.A u) + 2*j.s.high = chargedEnd j u := by
  unfold completeAt date chargedEnd
  push_cast
  ring

/-- All real pairs have to meet once in the final interval. Each
meeting locks separately, so one commonOn time for all is obtained
even though the first meetings may have different dates. -/
theorem joined (h : StripOn j e.y r a b) (f : funded j.s)
    (l : 0 < r.L) (right : r.R < j.s.Q) (ready : completeAt j a ≤ t)
    (last : t ≤ b) : addressed j.A e.y t := by
  have start : a ≤ date j a 11 := le_self_add
  have first : date j a 11 ≤ t := le_self_add.trans (le_self_add.trans ready)
  have full : e.occupied (date j a 11) b := h.filled f l right (first.trans last)
  have placed n (on : n < j.s.Q) :
      (Seventeen.row j.A e.y t n).kind = .member ∧ (Seventeen.row j.A e.y t n).addr.val = (n:ℤ) := by
    have m := (full _ on).live t ⟨first,last⟩
    exact ⟨m,h.stay.aligned n on t (start.trans first) last m⟩
  refine ⟨⟨⟨?_,?_⟩,?_⟩,placed⟩
  · intro n on
    simp [(placed _ on).1,Kind.live]
  · intro n on
    have ll := Nat.lt_of_succ_lt on
    have col := full n ll
    obtain ⟨z,d,hit⟩ := contact_in (dir:=true) ((h.safe n ll).narrow start le_rfl)
      col (u:=date j a 11+41*j.s.high) le_self_add (ready.trans last)
      (fun u c => h.facing (dir:=true) ll on
        ⟨start.trans (le_self_add.trans c.1),c.2.trans (ready.trans last)⟩
        (col.live u ⟨le_self_add.trans c.1,c.2.trans (ready.trans last)⟩))
    unfold contact at hit
    rw [forward_site] at hit
    exact full.lock f on d.1 (d.2.trans ready) last hit
  intro n on
  rw [Twelve.index,(placed n on).2,Int.emod_eq_of_lt (by omega) (by omega)]

end Slow
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
