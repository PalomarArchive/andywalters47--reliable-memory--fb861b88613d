module

public import Gacs.Paper.S17.ClockSlice
public import Gacs.Paper.S17.Endpoint

/-! 17.2 → physical edge clocks. A clean, adjacent pair actually supplies the letters of the merged column. The March debt is measured on those same rows. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Stage
variable (j : Stage p d) {x : ℤ} {r : Bool} {n : ℕ} {a u b t : Time}

abbrev markAt (x : ℤ) (a : Time) := markedData (j.cell (j.A.h x a)).2
abbrev countAt (x : ℤ) (a : Time) := (j.cell (j.A.h x a)).2.marchWait

/-- A clock sees the entire marked record of the neighboring
member, including the sign used by a scheduled adjustment. -/
theorem contact_at (l : member j.A x u) (peer : member j.A (Gap15.near j.A x r) u)
    (test : guard j.M j.A.h x u true) :
    let i := j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x))
    ((j.A.F (j.A.h x u)).color = (j.A.F (j.A.h (Gap15.near j.A x r) u)).color → i.adjacent r) ∧
      i.side r = j.cell (j.A.h (Gap15.near j.A x r) u) := by
  have ml : (j.A.F (j.A.h x u)).kind.live := by
    unfold member at l
    rw [l]
    trivial
  have nl : (j.A.F (j.A.h (Gap15.near j.A x r) u)).kind.live := by
    unfold member at peer
    rw [peer]
    trivial
  exact ⟨fun hue => observesSide (j:=r) j.issuer (j.ground.regular.legal u) test
      (j.ground.letters _ ml).1 (j.ground.letters _ nl) (p.fits_ink j.n hue),
    congrArg j.cell (showsSide (j:=r) j.issuer (j.ground.regular.legal u) test
      (j.ground.letters _ ml).1 (j.ground.letters _ nl))⟩

/-- With equal colors the adjacency bit is on as well. -/
theorem contact_on (hue : (j.A.F (j.A.h x u)).color = (j.A.F (j.A.h (Gap15.near j.A x r) u)).color)
    (l : member j.A x u) (peer : member j.A (Gap15.near j.A x r) u)
    (test : guard j.M j.A.h x u true) :
    let i := j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x))
    i.adjacent r ∧ i.side r = j.cell (j.A.h (Gap15.near j.A x r) u) :=
  ⟨(j.contact_at l peer test).1 hue,(j.contact_at l peer test).2⟩

/-- The raw port of a member holds the letter of the next member, in any color. -/
protected theorem raw_at (l : member j.A x u) (peer : member j.A (Gap15.near j.A x r) u)
    (test : guard j.M j.A.h x u true) :
    (Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x).side r = j.A.h (Gap15.near j.A x r) u := by
  have ml : (j.A.F (j.A.h x u)).kind.live := by
    unfold member at l
    rw [l]
    trivial
  have nl : (j.A.F (j.A.h (Gap15.near j.A x r) u)).kind.live := by
    unfold member at peer
    rw [peer]
    trivial
  exact rawSide (j:=r) j.issuer (j.ground.regular.legal u) test
    (j.ground.letters _ ml).1 (j.ground.letters _ nl)

/-- Any observed change of age between actual held members
must be a synchronization, ordinary March, or Finish. -/
theorem clock_at (physical : PhysicalRead j.A x u t) (l : member j.A x u)
    (m : member j.A x t) (peer : member j.A (Gap15.near j.A x r) u)
    (test : guard j.M j.A.h x u true)
    (hue : (j.A.F (j.A.h x u)).color = (j.A.F (j.A.h (Gap15.near j.A x r) u)).color)
    (change : (j.markAt x t).age ≠ (j.markAt x u).age) :
    ClockAction (j.markAt x u) (j.markAt (Gap15.near j.A x r) u)
      (j.markAt x t) r (j.countAt x u) := by
  obtain ⟨edge,seen⟩ := j.contact_at l peer test
  have h := physical_clock (j.physical (atTime j.A.h u) x _ physical.called) l m (edge hue) change
  rw [seen] at h
  exact h

/-- A simultaneous neighbor observation creates no extra
March debt. An actual switch pays the one-step bound directly. -/
theorem counter_back {y : ℤ} (g : PairGrid j.A.h x y a b)
    (run : MemberRun j.A x a b) (l : n < g.n) :
    smallDebt (j.markAt x (g.date n)) (j.markAt x (g.date (n+1)))
      (j.countAt x (g.date n)) (j.countAt x (g.date (n+1))) := by
  by_cases c : j.A.h x (g.date (n+1)) = j.A.h x (g.date n)
  · unfold markAt countAt
    rw [c]
    exact fun _ e => ⟨Nat.le_succ _,e⟩
  obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g run l c
  have at₁ := g.point (i:=n+1) l
  unfold markAt countAt
  rw [←eq]
  exact small_after (j.physical (atTime j.A.h v) x _ e.called)
    (run.live _ ⟨at₁.1,at₁.2.1⟩)

end Stage
end
end Gacs.Paper.Frontier
