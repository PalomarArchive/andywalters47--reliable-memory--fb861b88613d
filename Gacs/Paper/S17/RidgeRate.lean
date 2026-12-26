module

public import Gacs.Paper.S17.RidgeLedger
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

/-! Separate the unconditional fast price from a protected-face service conditional on the real handoff. -/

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

/-- The first rate is unconditional. The second needs a separate
local test of the handoff to the fast service on deep, young lips. -/
def fundedLip (s : Level) (c : Time) := c = 258 ∨ (c = 2825 ∧ meterGuard s)

/-- Every offered rate pays at least the original 258 periods. -/
theorem fundedLip.fast {s : Level} {c : Time} (h : fundedLip s c) : 258 ≤ c := by
  rcases h with rfl|⟨rfl,_⟩ <;> norm_num

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s} {dir : Bool}
include q

/-- All the input-only restrictions on the local handoff test
follow at each actual read, by rear depth and the protected run. -/
theorem paid_face (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (late : e.u+800000000020*j.s.high ≤ v)
    (stop : t ≤ e.v) (short : t ≤ b+100000*j.s.high)
    (seen : e.planted r a t) (gate : meterGuard j.s) :
    j.metered (Nineteen.place j.s e.y k) b t := by
  let x := Nineteen.place j.s e.y k
  have ext := edge.protected.1
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  intro u w start old end' step shortFast
  have far := (add_le_add_left ab _).trans start
  have au := le_self_add.trans far
  have h := old.trans end'
  have date : u ∈ Set.Icc a e.v := ⟨au,h.trans stop⟩
  have past : e.planted r a u := fun n side z time => seen n side z ⟨time.1,time.2.trans h⟩
  have depth := q.ridge_depth f cover edge date.2 past far
  have age := q.ridge_dry cover ext date (h.trans short) past
  have healthy := q.ridge_zero cover ext date past late edge.protected.2.1
  have m : (j.readControl x u).center.2.kind = .member :=
    (seen k ext u ⟨au,h⟩).1
  have live : (j.readControl x u).center.2.kind.live := by rw [m];trivial
  change (j.readControl x u).center.2.repair.healing.val = 0 at healthy
  simp only [Control.D.repair,ite_eq_left live] at healthy
  have n : (j.cell (j.h x w)).2.kind = .member := (seen k ext w ⟨au.trans old,end'⟩).1
  have young : (Control.cells (j.readControl x u)).center.doomed = true →
      (Control.cells (j.readControl x u)).center.age.val ≤ j.s.U-2*j.s.Q := by
    intro mark
    have := age mark
    change (stateRow j.r j.h e.y u k).age.val ≤ _
    omega
  have clear : ¬Control.purgeHere (j.readControl x u) := by
    rintro ⟨g,miss,_,thin|other|⟨mark,endAge⟩⟩
    · by_cases eq : g = dir
      · subst g; exact depth.2.not_ge thin
      have eq : g = !dir := by revert eq;cases g <;> cases dir <;> decide
      subst g
      exact miss depth.1
    · exact other m
    exact (young mark).not_gt endAge
  exact (gate _ _ (j.physical (atTime j.h u) x _ step) m n healthy young clear).resolve_left
    shortFast.not_ge

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
