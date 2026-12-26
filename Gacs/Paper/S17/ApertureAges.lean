module

public import Gacs.Paper.S17.ApertureLink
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

/-! §17.2. Exclude all work-period cuts on retained fresh members using the two old reserves. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}

variable (g : StripOn j x r a b) (lo : r.L ≤ k) (hi : k < r.R)
include g lo hi


omit g lo hi in
/-- A short chain can leave the upper dangerous range only
by approaching the cut or the corresponding lower range. -/
theorem near_terminal (seq : ℕ → Age j.s)
    (edges : ∀ n < k, |offset (seq n) (seq (n+1))| ≤ 1)
    (start : (seq 0).on = 0 ∨ j.s.U ≤ (seq 0).on+2*j.s.Q) :
    (seq k).on ≤ k ∨ j.s.U ≤ (seq k).on + k + 2*j.s.Q := by
  induction k with
  | zero => omega
  | succ k ih =>
    have d := edges k (by omega)
    have h := on_upper d
    have w := on_upper (reverse_amount d)
    have := ih fun n l => edges n (by omega)
    omega

/-- At a first putative loss, every earlier member of the new
interval was strictly between zero and the last 2Q ages. -/
theorem StripOn.away (f : funded j.s) (start : a ≤ t) (stop : t ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) t) :
    let y := stateRow j.r j.h x t k
    0 < y.age.on ∧ y.age.on+2*j.s.Q < j.s.U := by
  obtain ⟨d,chain⟩ := chain_exists f g.inspect g.current g.young g.empty start stop live
  obtain ⟨_,cap,tip⟩ := g.limit (dir:=d) lo hi
  let seq n := (stateRow j.r j.h x t (RecoveryWindow.behind k d n)).age
  have edges (n) (h : n < span r k d) : |offset (seq n) (seq (n+1))| ≤ 1 :=
    sibling_offset (g.link lo hi f chain start le_rfl stop (h.trans_le cap).le).2.2
  have far := g.reserve _ tip t ⟨start,stop⟩
  have L := g.L
  have R := g.R
  have h : delta < (seq (span r k d)).on ∧
      (seq (span r k d)).on+4*j.s.Q < j.s.U := far
  have notBad : ¬((seq 0).on = 0 ∨ j.s.U ≤ (seq 0).on+2*j.s.Q) := by
    intro bad
    have := near_terminal (j:=j) seq edges bad
    unfold delta at *
    omega
  simp only [seq,RecoveryWindow.behind,tsub_zero,add_zero,ite_self] at notBad
  dsimp only
  omega
end Chain
end Stage

end
end Gacs.Paper.Frontier
