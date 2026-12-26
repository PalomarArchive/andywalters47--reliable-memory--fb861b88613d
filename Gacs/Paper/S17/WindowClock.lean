module

public import Gacs.Paper.S17.LastAperture

/-! §17.2 → candidate. Recover the real old and grant clocks from the physical member histories and the old edge observations. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d) {u v t : Time} {i : ℕ}

/-- The two old pieces from the Purge row, and each genuine
first return in the gap, continue through the comparison date.
A premise about every possible starting row is unnecessary. -/
def inPlace :=
  ∀ i, i < z.j.s.Q → ∀ u, u ≤ z.readyBy →
    ((u = z.a ∧ z.survivesAt i) ∨ z.begins i u) →
    ∀ v, u ≤ v → v ≤ z.joinedBy → z.here i v

/-- For an old shoulder edge, only the two outstanding
age-changing observations across the Purge date are tested.
Grants have no corresponding hypothesis. -/
def oldReads :=
  ∀ i, i+1 < z.j.s.Q → i+1 < z.r.L ∨ z.r.R ≤ i →
    z.j.outstanding (z.site i) true z.a z.joinedBy ∧
    z.j.outstanding (z.site (i+1)) false z.a z.joinedBy

/-- At a single old endpoint there is no initial edge. -/
theorem endpoint_held (live : z.inPlace) : z.singleLife := by
  have width := (stages z.j.s).1
  intro i alone v a e
  exact live i (by omega) z.a (a.trans e)
    (.inl ⟨rfl,by unfold survivesAt;omega⟩) v a (e.trans le_self_add)

/-- A new or old presence at the start of a measured interval
is sustained by the first arrival or the corresponding old piece.
All guard observations are paid from the actual overlap window. -/
theorem physical_run (removed : z.removed) (live : z.inPlace)
    (past : z.recoveryPast) (room : z.sightTime) (tail : z.sightClear)
    (k : i < z.j.s.Q) (l : z.a ≤ u) (e : u ≤ z.readyBy)
    (start : z.survivesAt i ∨ z.here i u) (order : u ≤ v) (stop : v ≤ z.joinedBy) :
    MemberRun z.j.A (z.site i) u v := by
  refine ⟨z.j.ground,order,?_,?_⟩
  · intro w h
    by_cases out : z.survivesAt i
    · exact live i k z.a (l.trans e) (.inl ⟨rfl,out⟩) w (l.trans h.1) (h.2.trans stop)
    obtain ⟨b,b₀,p⟩ := z.entry_before removed out l (start.resolve_left out)
    exact live i k b (b₀.trans e) (.inr p) w (b₀.trans h.1) (h.2.trans stop)
  intro w h
  have up : 0 < z.j.M.P.upper := z.j.M.P.pos.trans_le z.j.M.P.ordered
  have now : z.look ≤ w :=
    (show z.look ≤ z.a from z.warmed.symm ▸ le_self_add).trans (l.trans h.1)
  exact (z.through_test past room tail k (now.trans_lt (lt_add_of_pos_right _ up))
    (h.2.trans stop)).2

/-- Each existing edge has a checked pair of physical clocks.
A prior outstanding observation is only consulted on the edge
of the original undamaged shoulder. -/
theorem prior_clocks (fund : Gap15.funded z.j.s) (removed : z.removed)
    (edges : z.oldEdges) (live : z.inPlace)
    (pending : z.oldReads) (past : z.recoveryPast)
    (room : z.sightTime) (tail : z.sightClear) : z.edgeRead := by
  intro i k out v l e
  have start : z.a ≤ z.readyBy := le_self_add.trans (z.ordinary_budget.trans le_self_add)
  have stop : v ≤ z.joinedBy := e.elim (fun h => h.trans le_self_add) Eq.le
  have a := Nat.lt_of_succ_lt k
  have tests := pending i k out
  exact z.j.clocks fund
    (z.physical_run removed live past room tail a le_rfl start
      (.inl (by unfold survivesAt; omega)) l stop)
    (z.physical_run removed live past room tail k le_rfl start
      (.inl (by unfold survivesAt; omega)) l stop)
    (edges i k out)
    (fun _ h => tests.1 _ ⟨h.1,h.2.trans stop⟩)
    (fun _ h => tests.2 _ ⟨h.1,h.2.trans stop⟩)

/-- Both columns of every entrance are checked from the
first joint through all comparisons. Even an outstanding
donor observation has zero age effect. -/
theorem grant_clocks (fund : Gap15.funded z.j.s) (removed : z.removed)
    (live : z.inPlace)
    (past : z.recoveryPast) (room : z.sightTime) (tail : z.sightClear) :
    z.grantRead := by
  intro i k u e grant v l z₀
  have start : z.a ≤ u := grant.elim (fun g => g.1.later.le) (fun g => g.1.later.le)
  have stop : v ≤ z.joinedBy := z₀.elim (fun h => h.trans le_self_add) Eq.le
  have a := Nat.lt_of_succ_lt k
  obtain ⟨m,n,contact,b,c⟩ := z.j.grant_open (b:=v) fund e
    (z.warm_column past a) (z.warm_column past k) grant
  have left := z.physical_run removed live past room tail a start e (.inr m) l stop
  have right := z.physical_run removed live past room tail k start e (.inr n) l stop
  exact z.j.clocks fund left right contact (b left) (c right)

end Window
end
end Gacs.Paper.Frontier
