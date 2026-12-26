module

public import Mine.TracesQuiet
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

/-! The loss of a pitch passes back to the neighbour that carries less load. A covered member that sees a
higher load on a neighbour that is not dying is marked at every read, and the mark holds while it is open.
So a refill beside a standing lip is not lost for good: within 267 dwells the lip falls or the link is there
again. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {a c g i s t u v w z : Time} {dir : Bool}

/-- The control port of a linked member is paired and shows the neighbour itself. -/
theorem link_port {side : Bool} (test : guard j.M j.A.h y i true) (meet : j.contact y side i) :
    paired (repairCells (readAt j.fields y i)) side ∧
      (readAt j.fields y i).side side = j.fields.repair (j.h (near j.A y side) i) := by
  have adj₀ := observesSide (j:=side) j.issuer (j.ground.regular.legal i) test
    (j.ground.letters _ meet.1).1 (j.ground.letters _ meet.2.1) (p.fits_ink j.n meet.2.2.2.1)
  have addr : (Gap15.Fields.nearby (A:=j.A) y i).adjacent side = true := by
    change (ports j.M.L (Gap15.Fields.nearby (A:=j.A) y i)).adjacent side = true at adj₀
    simp only [ports] at adj₀
    split at adj₀
    · exact adj₀
    contradiction
  have eq : (readAt j.fields y i).side side = j.fields.repair (j.h (near j.A y side) i) :=
    congrArg j.fields.repair (Gap15.contactSite (A:=j.A) addr)
  refine ⟨⟨addr,?_⟩,eq⟩
  change siblings (j.fields.repair (j.A.h y i)).toActor.toCell
    (j.fields.repair ((Gap15.Fields.nearby (A:=j.A) y i).side side)).toActor.toCell side
  rw [j.fields.actor,j.fields.actor,Gap15.contactSite (A:=j.A) addr]
  exact meet

/-- A member linked on both sides is not open. -/
theorem linked_covered (test : guard j.M j.A.h y i true) (meet : ∀ side, j.contact y side i) :
    ¬anyExposed (readAt j.fields y i) := by
  rintro ⟨r,_,unpaired,_⟩
  exact unpaired (link_port test (meet r)).1

/-- A higher neighbour behind a link is seen. -/
theorem linked_higher (test : guard j.M j.A.h y i true) (meet : j.contact y dir i)
    (inner : ¬endCell dir (j.markAt y i).toHead)
    (more : (j.fields.repair (j.h y i)).healing.val <
      (j.fields.repair (j.h (near j.A y dir) i)).healing.val) :
    Fourteen.higher (readAt j.fields y i) := by
  refine ⟨dir,fun e => inner
    ((congrArg (fun z => endCell dir z.toHead) (j.fields.actor (j.h y i))).mp e.2),?_⟩
  rw [(link_port test meet).2]
  exact more

/-- A higher neighbour behind a link that is not dying is seen as such. -/
theorem linked_live (test : guard j.M j.A.h y i true) (meet : j.contact y dir i)
    (inner : ¬endCell dir (j.markAt y i).toHead)
    (more : (j.fields.repair (j.h y i)).healing.val <
      (j.fields.repair (j.h (near j.A y dir) i)).healing.val)
    (awake : (j.fields.repair (j.h (near j.A y dir) i)).dying.self = false) :
    higherLive (readAt j.fields y i) := by
  refine ⟨dir,fun e => inner
    ((congrArg (fun z => endCell dir z.toHead) (j.fields.actor (j.h y i))).mp e.2),?_,?_⟩
  · rw [(link_port test meet).2]
    exact more
  rw [(link_port test meet).2]
  exact awake

/-- A mark survives as long as every read finds the member open or beside a higher load. -/
theorem mark_keeps (run : MemberRun j.A y u t)
    (bare : ∀ w r, PhysicalRead j.A y w r → r ∈ Set.Ioc u t →
      anyExposed (readAt j.fields y w) ∨ Fourteen.higher (readAt j.fields y w))
    (hot : (j.fields.repair (j.h y u)).decaying = true) :
    (j.fields.repair (j.h y t)).decaying = true := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have all (i : ℕ) (h : i ≤ g.n) : (j.fields.repair (j.h y (g.date i))).decaying = true := by
    induction i with
    | zero => rw [g.first]; exact hot
    | succ i ih =>
      have o := ih (Nat.le_of_succ_le h)
      by_cases eq : j.h y (g.date (i+1)) = j.h y (g.date i)
      · rw [eq]; exact o
      obtain ⟨w,hit,agree,mark⟩ := repair_step g run h eq
      have strict : u < g.date (i+1) := g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)
      have out := bare w _ hit ⟨strict,(g.point h).2.1⟩
      rw [←agree] at o
      have m := congrArg Prod.fst mark
      simp only at m
      rw [←m]
      have c : (readAt j.fields y w).center.decaying = true := o
      exact keep_mark _ _ out c
  have fin := all g.n le_rfl
  rwa [g.last] at fin

/-- A covered member beside a higher load for two dwells is marked, if the holder is not dying. -/
theorem higher_marks (run : MemberRun j.A y c z) (long : c+2*j.s.high ≤ z)
    (meet : ∀ w ∈ Set.Ico c z, ∀ side, j.contact y side w)
    (inner : ∀ w ∈ Set.Icc c z, ¬endCell dir (j.markAt y w).toHead)
    (more : ∀ w ∈ Set.Ico c z, (j.fields.repair (j.h y w)).healing.val <
      (j.fields.repair (j.h (near j.A y dir) w)).healing.val)
    (positive : ∀ w ∈ Set.Ico c z, 0 < (j.fields.repair (j.h y w)).healing.val)
    (awake : ∀ w ∈ Set.Ico c z, (j.fields.repair (j.h (near j.A y dir) w)).dying.self = false) :
    (j.fields.repair (j.h y z)).decaying = true := by
  have cz : c ≤ z := le_self_add.trans long
  obtain ⟨i,ci,iz,_,auth⟩ := run.latest long
  obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ auth
    (by rw [j.fields.actor]; exact run.active ⟨ci,iz.le⟩)
    (by rw [j.fields.actor]; exact run.active ⟨cz,le_rfl⟩)
  rw [real ⟨atTime j.h i,y,rfl⟩] at q
  have write := congrArg (fun z => z.2.1) q
  change (repairControl (readAt j.fields y i) (j.fields.delay (j.h y i))).2.1 =
    (j.fields.repair (j.h y z)).decaying at write
  have test := run.tests i ⟨ci,iz.le⟩
  rw [←write,fast_mark _ _ (linked_covered test (meet i ⟨ci,iz⟩))
    ⟨linked_live test (meet i ⟨ci,iz⟩ dir) (inner i ⟨ci,iz.le⟩) (more i ⟨ci,iz⟩) (awake i ⟨ci,iz⟩),.inl (positive i ⟨ci,iz⟩)⟩]

/-- Conditional pass back for a positive donor. A member y was linked on both sides for two dwells and saw more load behind the link in
direction dir, on a holder that was not dying. From date z on that link is gone. Then y itself is lost before z+267 dwells. -/
theorem pass_back (f : funded j.s) (run : MemberRun j.A y a t) (ac : a ≤ c) (long : c+2*j.s.high ≤ z)
    (zt : z ≤ t) (meet : ∀ w ∈ Set.Ico c z, ∀ side, j.contact y side w)
    (inner : ¬endCell dir (j.markAt y t).toHead)
    (more : ∀ w ∈ Set.Ico c z, (j.fields.repair (j.h y w)).healing.val <
      (j.fields.repair (j.h (near j.A y dir) w)).healing.val)
    (positive : ∀ w ∈ Set.Ico c z, 0 < (j.fields.repair (j.h y w)).healing.val)
    (awake : ∀ w ∈ Set.Ico c z, (j.fields.repair (j.h (near j.A y dir) w)).dying.self = false)
    (gone : ∀ w ∈ Set.Icc z t, ¬j.contact y dir w) : t < z+267*j.s.high := by
  have az : a ≤ z := ac.trans (le_self_add.trans long)
  have cz : c ≤ z := le_self_add.trans long
  have ends (w) (h : w ∈ Set.Icc a t) : ¬endCell dir (j.markAt y w).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run h.1 h.2,←j.stored f run run.first le_rfl]
    exact inner
  have total : z+j.s.high+266*j.s.high = z+267*j.s.high := by ring
  rcases lt_or_ge t (z+j.s.high) with soon|late
  · exact soon.trans_le (total ▸ le_self_add)
  have hot := higher_marks (run.during ac cz zt) long meet
    (fun w h => ends w ⟨ac.trans h.1,h.2.trans zt⟩) more positive awake
  have later := mark_keeps (run.during az le_self_add late) (fun w r hit date => by
    have rt : r ≤ t := date.2.trans late
    have wt : w ≤ t := hit.before.le.trans rt
    rcases lt_or_ge w z with pre|post
    · have cw : c ≤ w := by
        have h : c+j.s.high+j.s.high < w+j.s.high := by
          rw [add_assoc,←two_mul]
          exact long.trans_lt (date.1.trans hit.short)
        exact le_self_add.trans (lt_of_add_lt_add_right h).le
      have test := run.tests w ⟨ac.trans cw,wt⟩
      exact .inr (linked_higher test (meet w ⟨cw,pre⟩ dir) (ends w ⟨ac.trans cw,wt⟩)
        (more w ⟨cw,pre⟩))
    have m : (j.A.F (j.A.h y w)).kind = .member := run.live w ⟨az.trans post,wt⟩
    exact .inl ⟨dir,(member_exposed _ _ m).mpr ⟨fun q => gone w ⟨post,wt⟩ (read_link q),
      ends w ⟨az.trans post,wt⟩⟩⟩) hot
  exact total ▸ marked_falls f run az le_rfl late inner gone later
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.pass_back
