module

public import Gacs.Paper.S17.WarmBand
public import Gacs.Paper.S17.EndRow

/-! 17.2 → 19.5. One history to the settling date and stopped edge observations. Resolve the ordinary side without an assumed exposure or donor assignment. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

open Fourteen
abbrev lineAt :=
  OrdinaryRim z.j.A z.j.pulse z.e.left z.r z.a z.readyBy z.readyBy

/-- Restrict all active work, tests and age comparisons through
the date on which the seam is selected. -/
theorem before_seam (removed : z.removed) (edges : z.oldEdges)
    (age : z.youngThrough) (live : z.keptThrough) (addr : z.addressesThrough)
    (base : z.shoulder) (old : z.edgeRead) (grants : z.grantRead) (past : z.recoveryPast) :
    z.lineAt := by
  have duration := le_self_add.trans (z.ordinary_budget.trans
    (le_self_add : z.frontBy ≤ z.readyBy))
  refine ⟨⟨?_,fun i iq m => addr i iq z.a le_rfl duration m,edges⟩,
    ⟨z.j.ground,removed,edges,fun _ _ h => z.warm_column past (h.trans_le z.r.inside),age⟩,
    ⟨live,addr⟩,z.ordinary_budget.trans le_self_add,le_rfl,
    ⟨fun i h o v l e => old i h o v l (.inl e),
     fun i h u k act v l e => grants i h u k act v l (.inl e)⟩⟩
  intro i iq
  refine ⟨?_,base i iq⟩
  intro m
  by_contra! h
  exact removed _ h.1 h.2 m

/-- The two writer tests need only the additional final endpoint
after settling. All extended observations are at that one time. -/
theorem final_logs (old : z.edgeRead) (grants : z.grantRead) :
    Rivets z.j.A z.j.pulse z.e.left z.r z.a z.readyBy z.joinedBy := by
  have l : z.a ≤ z.joinedBy :=
    le_self_add.trans (z.ordinary_budget.trans (le_self_add.trans le_self_add))
  exact ⟨fun i h k => old i h k _ l (.inr rfl),
    fun i h u k act => grants i h u k act _ (k.trans le_self_add) (.inr rfl)⟩

/-- All working fronts are exposed on a missing side,
including an apparent age-zero germ at the period cut. -/
theorem open_front (reserve : Gap15.funded z.j.s) (r : z.lineAt) : z.exposure := by
  intro i k staffed gap b l e paired₀
  have ab : z.a ≤ b := le_self_add.trans l
  have bt := e.trans ((earlier z.j.A z.a k).trans r.enough)
  have pair := portal_pair (A:=z.j.A) (fun _ => rfl) paired₀
  have tests := r.remnant.hot _ (z.r.motion k).1 (z.r.motion k).2.1
  have law := (z.j.protocol reserve).table
  have left := tests.legal z.j.ground law (Or.inr ⟨!z.r.rightward,rfl⟩) ab bt
  have right := tests.legal z.j.ground law (Or.inl rfl) ab bt
  have adj : Gap15.near z.j.A (z.r.point z.j.A z.e.left (i+1)) (!z.r.rightward) =
      z.r.point z.j.A z.e.left i := z.r.neighbor _ _ k
  change FrontTests z.j.A (z.r.point z.j.A z.e.left (i+1)) z.a z.readyBy at tests
  have same : Gap15.near z.j.A (Seventeen.baseAt z.j.A z.e.left (z.r.addr (i+1)))
      (!z.r.rightward) = z.r.point z.j.A z.e.left i := adj
  rw [same] at left
  unfold Gap15.neighborsAt at pair
  rw [z.r.aimed _ _ k] at pair
  obtain ⟨u,au,ur,active⟩ := staffed
  have iq := z.r.on_grid k
  have alive := r.kept.stays _ iq u au ((ur.trans l).trans bt) active b (ur.trans l) bt
  have mark := r.kept.aligned _ iq b ab bt alive
  have permit := z.r.can_aim k (Seventeen.row z.j.A z.e.left b (z.r.addr i)) mark alive
  have absent := gap b l e
  have young := r.remnant.small _ (z.r.motion k).1 (z.r.motion k).2.1 b ab bt absent pair.2.1
  exact Seventeen.missed (left pair.1) (right pair.2.1) alive absent young
    (fun z₀ => permit.2 (Or.inl ⟨alive,z₀⟩)) pair

/-- Watch-depth, aging and physical retention are checked to the
last settled turn, for either direction of the actual front. -/
def front_duty (reserve : Gap15.funded z.j.s) (r : z.lineAt)
    (past : z.recoveryPast) :
    DutyLine z.j.fields z.j.portal z.e.left z.r z.a z.readyBy := by
  let P := z.j.protocol reserve
  refine ⟨z.j.ground,P,Control.releaseDelay,z.j.clearClock,actualLives z.j,
    r.kept,r.enough,fun _ => rfl,?_,?_,?_,?_⟩
  · intro i k n h u l e
    exact (z.warm_column past (z.r.enough k h.le)).check (Or.inl rfl)
      (le_self_add.trans l) (e.trans ((earlier z.j.A z.a k).trans r.enough))
  · intro i hi ready m b l e
    exact z.open_front reserve r i hi ready m b l e
  · intro i hi ready m b l e n short
    have bd := e.trans ((earlier z.j.A z.a hi).trans r.enough)
    exact r.watched_row P hi (le_self_add.trans l) bd (ahead r.kept hi ready m l bd) short
  intro i hi ready m
  left
  intro b l e
  have bd := e.trans ((earlier z.j.A z.a hi).trans r.enough)
  exact ⟨(z.warm_column past (z.r.enough hi le_rfl)).check (Or.inl rfl)
      (le_self_add.trans l) bd,
    fun inner => r.watched_last P hi (le_self_add.trans l) bd (ahead r.kept hi ready m l bd) inner⟩

end Window
end
end Gacs.Paper.Frontier
