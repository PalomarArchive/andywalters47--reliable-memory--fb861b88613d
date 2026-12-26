module

public import Gacs.Paper.S17.RivalService

/-! §17.2. An inward contact after a fully empty observed aperture is permanent on a retained interval. -/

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


/-- A true lip is not an end cell facing inward.
Every adjacent observation across it is a real pitch inside
the opening, regardless of which service order was chosen. -/
theorem edge_index (g : StripOn j x r a b)
    (h : mouth (j:=j) r k dir) (gap : r.L < r.R) :
    lip (j:=j) r k ∧ ∃ n, r.L ≤ n ∧ n < r.R ∧
      near j.A (Seventeen.baseAt j.A x k) dir = Seventeen.baseAt j.A x n := by
  have wide := g.L
  have spare := g.R
  have side := h.2.2
  cases dir
  · change k=r.R at side
    obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
    exact ⟨⟨⟨by omega,by omega⟩,.inr side⟩,n,by omega,by omega,(j.pitch_next x n).2⟩
  change k+1=r.L at side
  exact ⟨⟨⟨by omega,by omega⟩,.inl side⟩,k+1,by omega,by omega,(j.pitch_next x k).1⟩

/-- If the lip ever sees a sibling toward the opening,
that neighbor is a genuine new member, and the observed
contact persists to the end of this retained prefix. -/
theorem StripOn.lip_lock (g : StripOn j x r a b) (f : funded j.s)
    (lips : mature j x r a b)
    (h : mouth (j:=j) r k dir) (gap : r.L < r.R)
    (start : a ≤ t) (stop : t ≤ b)
    (touch : paired (Control.cells (j.readControl (Seventeen.baseAt j.A x k) t)) dir) :
    paired (Control.cells (j.readControl (Seventeen.baseAt j.A x k) b)) dir := by
  let y := Seventeen.baseAt j.A x k
  obtain ⟨outer,m,lo,hi,eq⟩ := edge_index g h gap
  obtain ⟨s,sa,old⟩ := lips k outer
  have live := old.live t ⟨(le_self_add.trans sa).trans start,stop⟩
  have meet : j.contact y dir t :=
    portal_pair (portal:=j.portal) (A:=j.A) (fun _ => rfl) touch
  have end₀ : ¬endCell dir (j.A.F (j.h y t)).toHead := by
    change ¬index (j.A.F (j.A.h (Seventeen.baseAt j.A x k) t)).toHead = _
    have on := outer.1.1
    rw [index,g.current.aligned _ on t start stop live,
      Int.emod_eq_of_lt (by omega) (by change (k:ℤ) < j.s.Q;omega)]
    exact h.protected.2.2
  have m₀ : member j.A (Seventeen.baseAt j.A x m) t := by
    have back : near j.A (Seventeen.baseAt j.A x m) (!dir) = y := by
      rw [←eq,opposite_pitch]
    have ask := at_member (j:= !dir) (g.inspect _ (hi.trans_le r.inside))
      j.ground (j.protocol f).table start stop (g.young m lo hi)
    change near j.A y dir = _ at eq
    rw [back,Bool.not_not,←eq] at ask
    have m := ask live end₀ meet
    rwa [←eq]
  obtain ⟨v,after,before,young,col⟩ := g.run lo hi f start stop m₀
  rw [←eq] at col young
  exact seam_locked f old col (sa.trans after.le) young.born young.count young.dim
    ⟨before,stop⟩ touch
end Chain
end Stage

end
end Gacs.Paper.Frontier
