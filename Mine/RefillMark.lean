module

public import Mine.RefillThin
public import Gacs.Paper.S17.ScarBond
public import Gacs.Paper.S17.SupportView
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

/-! A marked refilled member dies only after its front neighbour is gone, or after a link
between two living members broke within two dwells of a reading that saw it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a t v w : Time}

/-- The pair test on a control input is a true link of the two columns. -/
theorem read_link {dir : Bool} (h : paired (repairCells (readAt j.fields x t)) dir) :
    Gap15.neighborsAt j.A x dir t := by
  obtain ⟨adj,sib⟩ := h
  have addr : (Gap15.Fields.nearby (A:=j.A) x t).adjacent dir = true := adj
  change siblings (j.fields.repair (j.A.h x t)).toActor.toCell
    (j.fields.repair ((Gap15.Fields.nearby (A:=j.A) x t).side dir)).toActor.toCell dir at sib
  rw [j.fields.actor,j.fields.actor,Gap15.contactSite (A:=j.A) addr] at sib
  exact sib

/-- Two living members once linked stay linked, unless the link breaks within two dwells. -/
theorem link_kept (f : funded j.s) {dir : Bool} (main : MemberRun j.A x v t)
    (peer : MemberRun j.A (near j.A x dir) v t) (start : Gap15.neighborsAt j.A x dir v)
    (firm : ∀ w ∈ Set.Ioc v t, w < v+2*j.s.high → Gap15.neighborsAt j.A x dir w) :
    Gap15.neighborsAt j.A x dir t := by
  let P := fun c : Config ℤ j.L.S =>
    siblings (j.A.F (c x)).toCell (j.A.F (c (near j.A x dir))).toCell dir
  refine row_induction (g:=j.h) (a:=v) (b:=t) (grid p.qread j.w j.n) P ?_ ⟨main.first,le_rfl⟩
  intro w h old
  rcases h.1.eq_or_lt with rfl|later
  · exact start
  rcases lt_or_ge w (v+2*j.s.high) with soon|full
  · exact firm w ⟨later,h.2⟩ soon
  exact j.glue_at (r:=dir) f (main.until h.1 h.2) (peer.until h.1 h.2) full
    (fun _ z => old _ z)

/-- The complete list for a refilled member with a nonfatal load and an intact rear. -/
theorem front_loss {side : Bool} (f : funded j.s) (run : MemberRun j.A x a t)
    (born : switch j.A.h x a)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (awake : (j.cell (j.A.h x a)).2.death.dying = false)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (back : Backing j.portal j.h x side a t)
    (rear : ((localView j.portal j.h x t).side side).kind = .member)
    (seen : ∀ w ∈ Set.Icc a t, guard j.A.M j.A.h (near j.A x (!side)) w true)
    (act : PhysicalRead j.A x t w) (lost : ¬member j.A x w) :
    (Control.ending (j.readControl x t) ∧
      (Control.cells (j.readControl x t)).center.doomed = true) ∨
    ∃ v ∈ Set.Icc a t, Gap15.neighborsAt j.A x (!side) v ∧
      ¬endCell (!side) (j.markAt x v).toHead ∧
      ((∃ w ∈ Set.Icc v t, ¬member j.A (near j.A x (!side)) w) ∨
        ∃ w ∈ Set.Ioc v t, w < v+2*j.s.high ∧ ¬Gap15.neighborsAt j.A x (!side) w) := by
  rcases backed_loss run short load old timer awake dry back rear act lost with
    done|⟨_,⟨_,apart,bare⟩,v,r,hit,date,shut,_⟩
  · exact .inl done
  have first : a ≤ v := by
    by_contra! early
    exact hit.stable a early date.1 born
  have last : v ≤ t := hit.before.le.trans date.2
  have m : (j.A.F (j.A.h x t)).kind = .member := run.live t ⟨run.first,le_rfl⟩
  have n : (j.A.F (j.A.h x v)).kind = .member := run.live v ⟨first,last⟩
  have inner : ¬endCell (!side) (j.markAt x t).toHead := fun q => bare (.inl ⟨m,q⟩)
  have inner' : ¬endCell (!side) (j.markAt x v).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run first last,←j.stored f run run.first le_rfl]
    exact inner
  have pair : paired (repairCells (readAt j.fields x v)) (!side) := by
    by_contra no
    exact shut ⟨!side,(member_exposed _ _ n).mpr ⟨no,inner'⟩⟩
  have link := read_link pair
  refine .inr ⟨v,⟨first,last⟩,link,inner',?_⟩
  by_contra! firm
  have main := run.during first last le_rfl
  have peer : MemberRun j.A (near j.A x (!side)) v t :=
    ⟨run.ground,last,firm.1,fun w h => seen w ⟨first.trans h.1,h.2⟩⟩
  have kept := link_kept f main peer link firm.2
  have pair' := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
    (run.tests t ⟨run.first,le_rfl⟩) kept).1
  exact apart ⟨pair'.1,pair'.2⟩

end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.front_loss
