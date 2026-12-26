module

public import Mine.TracesRoot
public import Mine.RefillBlame
public import Gacs.Paper.S17.MarkCalls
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

/-! One refilled band member: its birth, the ways it can be lost, and the earlier loss of the neighbour
on its open side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i k m n : ℕ} {a b c g o s t u v w z : Time}
  {r : Rims j.s}

/-- A newborn member is unmarked. -/
theorem born_cold {dir : Bool} (f : funded j.s) (h : Restored j.A x dir u t v) :
    (j.fields.repair (j.h x t)).decaying = false := by
  have m : (atCell j.A ⟨x,t⟩).kind = .member := h.held _ ⟨le_rfl,h.ordered⟩
  obtain ⟨latent,_⟩ := h.born.issued m (j.protocol f).heal
  have act : Control.Follows (j.readControl x u) (j.cell (j.A.h x t)).2 :=
    j.physical (atTime j.A.h u) x _ h.born.1
  exact (mark_fresh act latent m).1

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- The life from a to the read t and the loss at w of a refilled member of pitch k. -/
structure Refill (e : j.RecoveryWindow) (v : Time) (k : ℕ) (a t w : Time) : Prop where
  after : dawn j v < a
  run : MemberRun j.A (Seventeen.baseAt j.A e.y k) a t
  fresh : j.FreshRun (Seventeen.baseAt j.A e.y k) a
  born : ∃ dir u, Restored j.A (Seventeen.baseAt j.A e.y k) dir u a t
  cold : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) a)).decaying = false
  timer : j.fields.delay (j.h (Seventeen.baseAt j.A e.y k) a) = loaded markDelay
  act : PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w
  gone : ¬member j.A (Seventeen.baseAt j.A e.y k) w

theorem Urgent.row_tests (q : e.Urgent i v a b) (on : k < j.s.Q) (hi : t ≤ v+60000000*j.s.high) :
    FrontTests j.A (Seventeen.baseAt j.A e.y k) (v+51190*j.s.high) t := by
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add hi
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have := rows k on
  rwa [ps] at this

/-- A loss after dawn is that of an original member or of a refill. -/
theorem Urgent.refill_of_fall (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (kr : k < r.R) (hw : w ≤ v+60000000*j.s.high)
    (bad : e.falls k (dawn j v) w) (new : ¬e.original v k w) : ∃ c t, e.Refill v k c t w := by
  obtain ⟨sw,gone,c,dc,cw,old⟩ := bad
  have on : k < j.s.Q := kr.trans_le r.inside
  have dw := dc.trans_lt cw
  have base : v+51190*j.s.high ≤ c := (dawn_late j v).trans dc
  obtain ⟨t,act,mem⟩ := outgoing cw
    ((q.row_tests on hw).check (.inl rfl) (base.trans cw.le) le_rfl) sw old
  obtain ⟨z,hz,no⟩ : ∃ z ∈ Set.Ico (dawn j v) w, ¬member j.A (Seventeen.baseAt j.A e.y k) z := by
    by_contra! all
    exact new ⟨dw,sw,gone,all⟩
  have zt : z ≤ t := by
    by_contra! late
    refine no ?_
    unfold member
    rw [act.held z late.le hz.2]
    exact mem
  have ht := act.before.le.trans hw
  have test : FrontTests j.A (Seventeen.baseAt j.A e.y k) (dawn j v) t := by
    refine ⟨((q.row_tests on ht).1).trans (dawn_late j v),fun y near' w' back speed =>
      (q.row_tests on ht).2 y near' w' ((dawn_late j v).trans_lt back) speed⟩
  obtain ⟨u,o,dir,sb,born⟩ := restoration j.ground (j.protocol f).table test
    (fun y y₀ y₁ => q.band_young f init big kr (dawn_late j v) ht y y₀ y₁) le_rfl mem ⟨z,⟨hz.1,zt⟩,no⟩
  exact ⟨o,t,sb,⟨j.ground,born.ordered,born.held,
      fun z h => test.check (.inl rfl) (sb.le.trans h.1) h.2⟩,
    fresh_run f test sb born.ordered born,⟨dir,u,born⟩,born_cold f born,born_timer f born,act,gone⟩

/-- The pitch at n steps, and the pitch beside it. -/
theorem step_beside {dir : Bool} (room : 0 < k) :
    near j.A (Seventeen.baseAt j.A x k) dir = Seventeen.baseAt j.A x (Support.walk dir k 1) := by
  have := Support.walk_near (j:=j) (x:=x) dir room
  rwa [show Support.walk dir k 0 = k by cases dir <;> simp [Support.walk]] at this

/-- The refill was lost open on the side s, marked, and not through the full load. -/
def Refill.openOn (_ : e.Refill v k a t w) (s : Bool) : Prop :=
  (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).decaying = true ∧
    ¬endCell s (j.markAt (Seventeen.baseAt j.A e.y k) t).toHead ∧
    ¬j.contact (Seventeen.baseAt j.A e.y k) s t

/-- The refill is never under an order to retire at an age above U-2Q. -/
def Refill.unforged (_ : e.Refill v k a t w) : Prop :=
  ∀ z ∈ Set.Icc a t, ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).doomed = true ∧
    j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).age.val)

/-- Whatever the refill is linked to, away from the cut, is a member. -/
def Refill.peers (_ : e.Refill v k a t w) : Prop :=
  ∀ s, ¬endCell s (j.markAt (Seventeen.baseAt j.A e.y k) t).toHead → ∀ o ∈ Set.Icc a t,
    j.contact (Seventeen.baseAt j.A e.y k) s o →
      member j.A (near j.A (Seventeen.baseAt j.A e.y k) s) o

/-- The causes of the loss of a refill: at most 21 pitches behind an open side, or a mark and a side that
was linked less than 268 dwells before, or the full load. -/
theorem Refill.cause (h : e.Refill v k a t w) (f : funded j.s)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (calm : h.unforged) :
    (∃ side, ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side ∧
      ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta) ∨
    ∃ s, h.openOn s ∧
      ((∃ o ∈ Set.Icc a t, t ≤ o+267*j.s.high ∧ j.contact (Seventeen.baseAt j.A e.y k) s o) ∨
        ∃ o ∈ Set.Icc a t,
          (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) o)).healing.val = healSpan) := by
  let x := Seventeen.baseAt j.A e.y k
  have dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val) := calm
  have here : t ∈ Set.Icc a t := ⟨h.run.first,le_rfl⟩
  have m : (j.A.F (j.A.h x t)).kind = .member := h.run.live t here
  have size : 0 < j.s.Q := by have := (stages j.s).1; omega
  rcases departure (j.physical (atTime j.h t) x _ h.act.called) m h.gone with fin|⟨_,_,why⟩
  · have last : (j.A.F (j.A.h x t)).age.val = j.s.U-1 := fin.1.1
    have same : (j.fields.repair (j.h x t)).age.val = (j.A.F (j.A.h x t)).age.val :=
      congrArg (fun c => c.age.val) (j.fields.actor (j.h x t))
    have doom : (j.fields.repair (j.h x t)).doomed = true :=
      (congrArg (fun c => c.doomed) (j.fields.actor (j.h x t))).trans fin.2
    have st := stages j.s
    have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
    exact (dry t here ⟨doom,by omega⟩).elim
  rcases why with ⟨side,blocked,_,thin|kind|final⟩|⟨hot,side,_,apart,bare⟩
  · exact .inl ⟨side,blocked,thin⟩
  · exact (kind m).elim
  · exact (dry t here final).elim
  have inner : ¬endCell side (j.markAt x t).toHead := fun q => bare (.inl ⟨m,q⟩)
  have cut : ¬j.contact x side t := fun q => by
    have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground (h.run.tests t here) q).1
    exact apart ⟨pair.1,pair.2⟩
  refine .inr ⟨side,⟨hot,inner,cut⟩,?_⟩
  by_contra! none
  obtain ⟨gap,load⟩ := none
  have low : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan := fun w hw => by
    have top := (j.fields.repair (j.h x w)).healing.isLt
    have : (j.fields.repair (j.h x w)).healing.val ≠ healSpan := load w hw
    omega
  by_cases long : a+267*j.s.high ≤ t
  · obtain ⟨g,hg⟩ := exists_add_of_le long
    have eq : a+g+267*j.s.high = t := by rw [hg]; ring
    refine (open_death (z:=a+g) f h.run le_self_add short low h.timer dry inner (fun w hw q => ?_) hot).ne
      eq.symm
    refine gap w ⟨le_self_add.trans hw.1,hw.2⟩ ?_ q
    rw [←eq]
    exact add_le_add_left hw.1 _
  have brief : t ≤ a+267*j.s.high := (not_le.mp long).le
  refine Bool.noConfusion ((open_hold h.run (brief.trans ?_) low (by rw [h.timer]; decide) dry
    (fun o r hit date => ?_) h.cold).symm.trans hot)
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have ao : a ≤ o := by
    by_contra! early
    exact hit.stable a early date.1 h.fresh.born
  have ot : o ≤ t := hit.before.le.trans date.2
  have n : (j.A.F (j.A.h x o)).kind = .member := h.run.live o ⟨ao,ot⟩
  have inner' : ¬endCell side (j.markAt x o).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f h.run ao ot,←j.stored f h.run h.run.first le_rfl]
    exact inner
  exact ⟨side,(member_exposed _ _ n).mpr ⟨fun q => gap o ⟨ao,ot⟩
    (brief.trans (add_le_add_left ao _)) (read_link q),inner'⟩⟩

/-- The neighbour that a refill was linked to at o and is not linked to at t was a member at o and is lost
after o, by t. -/
theorem Refill.before (h : e.Refill v k a t w) (q : e.Urgent i v c b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (lane : e.Bay r)
    (last : t ≤ v+60000000*j.s.high) (out : e.planted r c t)
    (pair : h.peers)
    (lk : r.L ≤ k) (kr : k < r.R) {s : Bool} (side : h.openOn s) (date : o ∈ Set.Icc a t)
    (meet : j.contact (Seventeen.baseAt j.A e.y k) s o) :
    r.L ≤ Support.walk s k 1 ∧ Support.walk s k 1 < r.R ∧ member j.A (Seventeen.baseAt j.A e.y (Support.walk s k 1)) o ∧
      ∃ u, o < u ∧ u ≤ t ∧ e.falls (Support.walk s k 1) (dawn j v) u ∧
        ∀ z ∈ Set.Ico o u, member j.A (Seventeen.baseAt j.A e.y (Support.walk s k 1)) z := by
  obtain ⟨hot,inner,cut⟩ := side
  have ll := lane.l
  have hh := lane.h
  have room : 0 < k := by omega
  have on : Support.walk s k 1 < j.s.Q := by cases s <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have eq := step_beside (j:=j) (x:=e.y) (dir:=s) room
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have early : v+51190*j.s.high+2*j.s.high ≤ a := by
    refine le_trans ?_ h.after.le
    unfold dawn
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have test := q.row_tests on last
  have age : Seventeen.young j.A (Seventeen.baseAt j.A e.y (Support.walk s k 1)) (v+51190*j.s.high) t :=
    fun z z₀ z₁ other live => (Nat.le_add_right _ _).trans_lt
      (q.after_clearance f init big on ⟨z₀,z₁.trans last⟩ other live)
  rw [←eq] at test age
  have now := pair s inner o date meet
  obtain ⟨z,hz,no⟩ : ∃ z ∈ Set.Icc o t, ¬member j.A (near j.A (Seventeen.baseAt j.A e.y k) s) z := by
    by_contra! kept
    exact cut (link_holds f h.run h.fresh early test age date meet kept)
  rw [eq] at now no
  have dawn' : dawn j v ≤ o := h.after.le.trans date.1
  have band : r.L ≤ Support.walk s k 1 ∧ Support.walk s k 1 < r.R := by
    by_contra o'
    refine no (out _ ⟨on,by omega⟩ z ⟨?_,hz.2⟩).1
    exact ((le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      (le_self_add.trans (dawn_late j v))))).trans dawn').trans hz.1
  obtain ⟨u,ou,uz,sw,gone,hist⟩ := firstExit (x:=Seventeen.baseAt j.A e.y (Support.walk s k 1))
    (P:=fun q => (j.A.F q).kind = .member)
    j.ground.regular.right j.ground.regular.finite hz.1 now no
  exact ⟨band.1,band.2,now,u,ou,uz.trans hz.2,⟨sw,gone,o,dawn',ou,fun q h => hist q h.1 h.2⟩,
    fun q h => hist q h.1 h.2⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Refill.cause
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Refill.before
