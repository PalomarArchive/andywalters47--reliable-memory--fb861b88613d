module

public import Mine.RefillQuick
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

/-! Each loss of a refilled member follows the loss of its front neighbour by less than 268 dwells,
and that neighbour was still linked to it at every date before its own loss. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {s a t v w : Time}

/-- A link of a refilled member to a neighbouring member lasts as long as both of them live. -/
theorem link_holds {dir : Bool} (f : funded j.s) (run : MemberRun j.A x a t)
    (fresh : j.FreshRun x a) (early : s+2*j.s.high ≤ a)
    (test : FrontTests j.A (near j.A x dir) s t)
    (age : Seventeen.young j.A (near j.A x dir) s t)
    (h : v ∈ Set.Icc a t) (meet : j.contact x dir v)
    (kept : ∀ w ∈ Set.Icc v t, member j.A (near j.A x dir) w) : j.contact x dir t := by
  obtain ⟨b,bv,start,col⟩ := peer_start f early test age h.1 h.2 (kept v ⟨le_rfl,h.2⟩) kept
  exact grant_lock f run col fresh start h.1 bv h.2 meet

/-- A linked neighbour of a member away from its cut is a member. -/
theorem linked_member {dir : Bool} (f : funded j.s) (run : MemberRun j.A x a t) (sa : s ≤ a)
    (test : FrontTests j.A (near j.A x dir) s t)
    (age : Seventeen.young j.A (near j.A x dir) s t)
    (middle : ∀ w ∈ Set.Icc a t, (j.A.F (j.A.h x w)).age.val+2*j.s.Q ≤ j.s.U)
    (inner : ¬endCell dir (j.markAt x t).toHead)
    (h : v ∈ Set.Icc a t) (meet : j.contact x dir v) : member j.A (near j.A x dir) v := by
  have size : 0 < j.s.Q := by have := (stages j.s).1; omega
  have back₀ : near j.A (near j.A x dir) (!dir) = x := opposite_pitch j x dir
  have here : ¬endCell dir (j.markAt x v).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run h.1 h.2,←j.stored f run run.first le_rfl]
    exact inner
  have ask := at_contact (j:= !dir) test j.ground (j.protocol f).table (sa.trans h.1) h.2 age
  rw [back₀,Bool.not_not] at ask
  refine (ask (run.live v h) here meet).elim id fun cut => ?_
  have last : (j.A.F (j.A.h x v)).age.val = j.s.U-1 := cut.2
  have := middle v h
  omega

/-- The timed single cause: the front neighbour was a linked member at a date v less than 268
dwells before the fatal read, and was lost between v and that read. -/
theorem refill_blame {side : Bool} (f : funded j.s) (run : MemberRun j.A x a t)
    (fresh : j.FreshRun x a)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (awake : (j.cell (j.A.h x a)).2.death.dying = false)
    (middle : ∀ w ∈ Set.Icc a t, (j.A.F (j.A.h x w)).age.val+2*j.s.Q ≤ j.s.U)
    (back : Backing j.portal j.h x side a t)
    (rear : ((localView j.portal j.h x t).side side).kind = .member)
    (early : s+2*j.s.high ≤ a)
    (test : FrontTests j.A (near j.A x (!side)) s t)
    (age : Seventeen.young j.A (near j.A x (!side)) s t)
    (act : PhysicalRead j.A x t w) (lost : ¬member j.A x w) :
    ¬j.contact x (!side) t ∧
    ∃ v ∈ Set.Ico a t, t < v+268*j.s.high ∧ j.contact x (!side) v ∧
      member j.A (near j.A x (!side)) v ∧
      ∃ z ∈ Set.Ioc v t, ¬member j.A (near j.A x (!side)) z := by
  have size : 0 < j.s.Q := by have := (stages j.s).1; omega
  have sa : s ≤ a := le_self_add.trans early
  have dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val) := fun w h bad => by
    have same : (j.fields.repair (j.h x w)).age.val = (j.A.F (j.A.h x w)).age.val :=
      congrArg (fun c => c.age.val) (j.fields.actor (j.h x w))
    have := middle w h
    have := bad.2
    omega
  have m : (j.A.F (j.A.h x t)).kind = .member := run.live t ⟨run.first,le_rfl⟩
  rcases backed_loss run short load old timer awake dry back rear act lost with
    ⟨fin,_⟩|⟨hot,⟨_,apart,bare⟩,_⟩
  · have last : (j.A.F (j.A.h x t)).age.val = j.s.U-1 := fin.1
    have := middle t ⟨run.first,le_rfl⟩
    omega
  have inner : ¬endCell (!side) (j.markAt x t).toHead := fun q => bare (.inl ⟨m,q⟩)
  have cut : ¬j.contact x (!side) t := fun q => by
    have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
      (run.tests t ⟨run.first,le_rfl⟩) q).1
    exact apart ⟨pair.1,pair.2⟩
  refine ⟨cut,?_⟩
  obtain ⟨v,h,near₀,meet⟩ : ∃ v ∈ Set.Icc a t, t < v+268*j.s.high ∧ j.contact x (!side) v := by
    by_contra! none
    by_cases long : a+267*j.s.high ≤ t
    · obtain ⟨e,he⟩ := exists_add_of_le long
      have eq : (a+e)+267*j.s.high = t := by rw [he]; ring
      have quick := open_death (z:=a+e) f run le_self_add short load timer dry inner
        (fun w h q => ?_) hot
      · exact quick.ne eq.symm
      refine none w ⟨le_self_add.trans h.1,h.2⟩ ?_ q
      have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
      calc t = (a+e)+267*j.s.high := eq.symm
        _ ≤ w+267*j.s.high := add_le_add_left h.1 _
        _ < w+268*j.s.high := add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
    obtain ⟨v,h,_,meet,_⟩ := refill_cause f run fresh short load old timer awake middle back rear
      early test age act lost
    refine none v ⟨h.1,h.2.le⟩ ?_ meet
    have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    calc t < a+267*j.s.high := not_le.mp long
      _ ≤ v+267*j.s.high := add_le_add_left h.1 _
      _ ≤ v+268*j.s.high := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have now := linked_member f run sa test age middle inner h meet
  have gone : ∃ z ∈ Set.Icc v t, ¬member j.A (near j.A x (!side)) z := by
    by_contra! kept
    exact cut (link_holds f run fresh early test age h meet kept)
  obtain ⟨z,l,no⟩ := gone
  have lt : v < z := lt_of_le_of_ne l.1 (by rintro rfl; exact no now)
  exact ⟨v,⟨h.1,lt.trans_le l.2⟩,near₀,meet,now,z,⟨lt,l.2⟩,no⟩

end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.refill_blame
