module

public import Mine.ShoreDeep
public import Mine.Spare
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

/-! Losses in a constant stretch with no margin between the opening and the ends of the row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a s t u v w z : Time}


/-- `loss_cause` with the side of a purge named: it is never the outer side of an end cell. -/
theorem loss_cause_inner (f : funded j.s) (run : MemberRun j.A x a t) (az : a ≤ z)
    (eq : z+267*j.s.high = t)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (act : PhysicalRead j.A x t w) (lost : ¬member j.A x w) :
    (∃ side, ¬supportsAt (Control.cells (j.readControl x t)) side ∧ ¬endCell side (j.markAt x t).toHead ∧
      ((j.readControl x t).center.2.depth (!side)).val ≤ delta) ∨
    ∃ side, (j.fields.repair (j.h x t)).decaying = true ∧
      ¬endCell side (j.markAt x t).toHead ∧ ¬j.contact x side t ∧
      ((∃ v ∈ Set.Icc z t, j.contact x side v) ∨
        (j.fields.delay (j.h x (z+j.s.high))).val < 100000 ∨
        ∃ v ∈ Set.Icc (z+j.s.high) t, (j.fields.repair (j.h x v)).healing.val = healSpan) := by
  have here : t ∈ Set.Icc a t := ⟨run.first,le_rfl⟩
  have m : (j.A.F (j.A.h x t)).kind = .member := run.live t here
  have k₀ : (j.readControl x t).center.2.kind = .member := m
  rcases departure (j.physical (atTime j.h t) x _ act.called) m lost with fin|⟨_,_,why⟩
  · refine (dry t here ⟨fin.2,?_⟩).elim
    have last : (j.fields.repair (j.h x t)).age.val = j.s.U-1 := fin.1.1
    have : 210 ≤ j.s.Q := (stages j.s).1
    have : 4*j.s.Q ≤ j.s.U := by unfold Level.U; omega
    omega
  rcases why with ⟨side,blocked,bare,thin|kind|final⟩|⟨hot,side,_,apart,bare⟩
  · exact .inl ⟨side,blocked,fun q => Control.purge_member _ k₀ bare (.inl ⟨m,q⟩),thin⟩
  · exact (kind k₀).elim
  · exact (dry t here final).elim
  have inner : ¬endCell side (j.markAt x t).toHead := fun q => bare (.inl ⟨m,q⟩)
  have cut : ¬j.contact x side t := fun q => by
    have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground (run.tests t here) q).1
    exact apart ⟨pair.1,pair.2⟩
  refine .inr ⟨side,hot,inner,cut,?_⟩
  by_contra! none
  obtain ⟨gap,timer,load⟩ := none
  have split : z+j.s.high+266*j.s.high = t := by rw [←eq]; ring
  have zu : z ≤ z+j.s.high := le_self_add
  have ut : z+j.s.high ≤ t := split ▸ le_self_add
  have au := az.trans zu
  by_cases old : (j.fields.repair (j.h x (z+j.s.high))).decaying = true
  · exact (marked_falls f run az le_rfl ut inner (fun w h => gap w h) old).ne split.symm
  refine Bool.noConfusion ((open_hold (run.during au ut le_rfl) ?_ (fun w h => ?_) timer
    (fun w h => dry w ⟨au.trans h.1,h.2⟩) ?_ (Bool.eq_false_iff.mpr old)).symm.trans hot)
  · rw [←split]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  · have top := (j.fields.repair (j.h x w)).healing.isLt
    have := load w h
    omega
  intro v r hit date
  have zv : z ≤ v := by
    have h : z+j.s.high < v+j.s.high := date.1.trans hit.short
    exact (lt_of_add_lt_add_right h).le
  have vt : v ≤ t := hit.before.le.trans date.2
  have n : (j.A.F (j.A.h x v)).kind = .member := run.live v ⟨az.trans zv,vt⟩
  have inner' : ¬endCell side (j.markAt x v).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run (az.trans zv) vt,←j.stored f run run.first le_rfl]
    exact inner
  exact ⟨side,(member_exposed _ _ n).mpr ⟨fun q => gap v ⟨zv,vt⟩ (read_link q),inner'⟩⟩

end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {r : Rims j.s} {a b c g i t u v w z : Time}
  {k m n : ℕ}

/-- A member open on one side has 21 linked members on the other, as soon as the row has 21 pitches there. -/
theorem Fixed.side_thick {dir : Bool} (h : Fixed j x r a b) (f : funded j.s) (lo : 0 < k)
    (hi : k+1 < j.s.Q) (room : if dir then k+21 < j.s.Q else 20 < k) (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) (!dir) w)
    (long : a+349*j.s.high ≤ b) (small : n ≤ 20) :
    MemberRun j.A (Seventeen.baseAt j.A x (walk dir k (n+1))) a b ∧
      ∀ w ∈ Set.Icc (a+349*j.s.high) b, j.contact (Seventeen.baseAt j.A x (walk dir k n)) dir w := by
  cases dir
  · simp only [Bool.false_eq_true,ite_false] at room
    simp only [walk,Bool.false_eq_true,ite_false]
    induction n with
    | zero =>
      obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      exact h.stem_step (n:=0) f (by omega) run gap long small run
    | succ n ih =>
      obtain ⟨i,rfl⟩ : ∃ i, k = i+1+(n+1) := ⟨k-(n+1)-1,by omega⟩
      have := (ih (by omega)).1
      rw [show i+1+(n+1)-(n+1) = i+1 by omega] at this ⊢
      rw [show i+1+(n+1)-(n+1+1) = i by omega]
      exact h.stem_step f (by omega) run gap long small this
  simp only [ite_true] at room
  simp only [walk,ite_true]
  exact h.rooted f (by omega) run gap long (by omega) small

/-- Links between members of the stretch give the stored depth after 126 dwells, whatever
death announcements the members carry. -/
theorem Fixed.side_deep {dir : Bool} (h : Fixed j x r a b) (f : funded j.s) (lo : 0 < k)
    (hi : k+1 < j.s.Q) (room : if dir then k+21 < j.s.Q else 20 < k) (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) (!dir) w)
    (long : a+475*j.s.high ≤ b) :
    delta < ((j.portal.repair (j.h (Seventeen.baseAt j.A x k) b)).depth dir).val := by
  have first : a+349*j.s.high ≤ b :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  have thick (n) (hn : n ≤ 20) := h.side_thick (dir:=dir) (n:=n) f lo hi room run gap first hn
  have start : walk dir k 0 = k := by cases dir <;> simp [walk]
  have inside (n) (hn : n ≤ 20) : 0 < walk dir k n ∧ walk dir k n+1 < j.s.Q := by
    cases dir <;> simp [walk] at room ⊢ <;> omega
  have runs (n) (hn : n ≤ 21) : MemberRun j.A (Seventeen.baseAt j.A x (walk dir k n)) a b := by
    cases n with
    | zero => rw [start]; exact run
    | succ n => exact (thick n (by omega)).1
  have back : SlowBacking j (Seventeen.baseAt j.A x k) dir (a+349*j.s.high) b := by
    refine ⟨fun n => Seventeen.baseAt j.A x (walk dir k n),by simp only [start],
      fun n short => (runs n (by unfold delta at short; omega)).during
        (le_self_add (b:=349*j.s.high)) first le_rfl,?_⟩
    intro n short
    unfold delta at short
    have next : near j.A (Seventeen.baseAt j.A x (walk dir k n)) dir = Seventeen.baseAt j.A x (walk dir k (n+1)) := by
      cases dir
      · exact walk_near false (by simp only [Bool.false_eq_true,ite_false] at room; omega)
      simp only [walk,ite_true]
      exact forward_site j.A x (k+n)
    refine ⟨next,fun u l w => ?_⟩
    have date : u ∈ Set.Icc a b := ⟨le_self_add.trans l,w⟩
    have link := (thick n (by omega)).2 u ⟨l,w⟩
    obtain ⟨pair,_⟩ := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
      ((runs n (by omega)).tests u date) link
    refine ⟨pair,?_⟩
    have := inside n (by omega)
    exact h.inner dir (by omega) date ((runs n (by omega)).live u date) (by
      cases dir <;> simp <;> omega)
  refine back.deep (le_trans (le_of_eq ?_) long) le_rfl
  change a+349*j.s.high+126*j.s.high = _
  ring

/-- `side_loss` with no margin at all: a member lost late in a constant stretch was open on one side since 41 dwells
after the start, and either its mark timer had nearly run out or the row has at most 20 pitches behind it on the other
side. So near an end only a stub between the opening and that end is short of support. -/
theorem Fixed.side_loss (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (dry : ∀ v ∈ Set.Icc a b, frayed j x k v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).age.val))
    (early : a+516*j.s.high ≤ u) (eq : u+267*j.s.high = b)
    (live : member j.A (Seventeen.baseAt j.A x k) b)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A x k) b w)
    (lost : ¬member j.A (Seventeen.baseAt j.A x k) w) :
    ∃ side, (if side then k+1 < j.s.Q else 0 < k) ∧
      (∀ v ∈ Set.Icc (a+41*j.s.high) b, ¬j.contact (Seventeen.baseAt j.A x k) side v) ∧
      ((j.fields.delay (j.h (Seventeen.baseAt j.A x k) (u+j.s.high))).val < 100000 ∨
        if side then k ≤ 20 else j.s.Q ≤ k+21) := by
  have ub : u ≤ b := eq ▸ le_self_add
  have au : a ≤ u := le_self_add.trans early
  have ab := au.trans ub
  have here : b ∈ Set.Icc a b := ⟨ab,le_rfl⟩
  have run := h.run on here live
  have big {s t : Time} (st : s ≤ t) : a+s*j.s.high ≤ a+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have away {dir : Bool} (free : ¬endCell dir (j.markAt (Seventeen.baseAt j.A x k) b).toHead) :
      if dir then k+1 < j.s.Q else 0 < k := by
    have addr : (j.markAt (Seventeen.baseAt j.A x k) b).toHead.addr.val = (k:ℤ) := h.stay.aligned k on b ab le_rfl live
    by_contra last
    apply free
    unfold endCell index
    rw [addr,Int.emod_eq_of_lt (Int.natCast_nonneg k) (by exact_mod_cast on)]
    cases dir
    · have z : k = 0 := by simpa using last
      rw [z]; rfl
    have z : j.s.Q ≤ k+1 := by simpa using last
    change (k:ℤ) = (j.s.Q:ℤ)-1
    omega
  have inner (dir : Bool) (off : if dir then k+1 < j.s.Q else 0 < k) {v} (hv : v ∈ Set.Icc a b) :=
    h.inner dir on hv (run.live v hv) off
  have peer (dir : Bool) (off : if dir then k+1 < j.s.Q else 0 < k) : ∃ m < j.s.Q, near j.A (Seventeen.baseAt j.A x k) dir =
      Seventeen.baseAt j.A x m := by
    cases dir
    · simp only [Bool.false_eq_true,ite_false] at off
      exact ⟨k-1,by omega,by
        obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        rw [prior_site]; rfl⟩
    simp only [ite_true] at off
    exact ⟨k+1,off,forward_site j.A x k⟩
  have never (dir : Bool) (off : if dir then k+1 < j.s.Q else 0 < k) (cut : ¬j.contact (Seventeen.baseAt j.A x k) dir b) (v)
      (hv : v ∈ Set.Icc (a+41*j.s.high) b) : ¬j.contact (Seventeen.baseAt j.A x k) dir v :=
    fun meet => by
      obtain ⟨m,om,site⟩ := peer dir off
      exact cut (h.lasts f om site run (inner dir off ⟨le_self_add.trans hv.1,hv.2⟩)
        hv.1 hv.2 le_rfl meet).2
  rcases loss_cause_inner f (run.during au ub le_rfl) le_rfl eq
      (fun v hv => dry v ⟨au.trans hv.1,hv.2⟩ (h.frayed_back f on live act lost (dry b here) v
        ⟨((big (by norm_num)).trans early).trans hv.1,hv.2⟩)) act lost with
    ⟨side,blocked,free,thin⟩|⟨side,_,free,cut,why⟩
  · have off := away free
    have cut : ¬j.contact (Seventeen.baseAt j.A x k) side b := fun meet => by
      obtain ⟨m,om,site⟩ := peer side off
      have mate := (h.peer f om here site live (inner side off here) meet).live b here
      obtain ⟨pair,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
        (run.tests b here) meet
      refine blocked ⟨⟨pair.1,pair.2⟩,fun _ => ?_⟩
      rw [site] at read
      exact (congrArg (fun z : Repair j.s => z.kind) read).trans mate
    refine ⟨side,off,never side off cut,?_⟩
    by_contra! both
    have warm : a ≤ a+41*j.s.high := le_self_add
    have last : a+41*j.s.high ≤ b := (big (by norm_num)).trans (early.trans ub)
    have deep := (h.cut warm last le_rfl).side_deep (dir:= !side) f (by
        have := both.2; cases side <;> simp at this off ⊢ <;> omega) (by
        have := both.2; cases side <;> simp at this off ⊢ <;> omega) (by
        have := both.2; cases side <;> simp at this ⊢ <;> omega)
      (run.during warm last le_rfl)
      (fun v hv => by rw [Bool.not_not]; exact never side off cut v hv) (by
        rw [add_assoc,←add_mul]
        exact (le_of_eq (by norm_num)).trans (early.trans ub))
    exact absurd thin (not_le.mpr deep)
  have off := away free
  rcases why with ⟨v,hv,meet⟩|timer|load
  · exact (never side off cut v ⟨(big (by norm_num)).trans (early.trans hv.1),hv.2⟩ meet).elim
  · exact ⟨side,off,never side off cut,.inl timer⟩
  obtain ⟨v,hv,full⟩ := load
  refine (open_light f run le_self_add (inner side off here) (never side off cut) ?_ ?_ hv.2 full).elim
  · rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans (early.trans ub)
  refine le_trans ?_ hv.1
  exact add_le_add_left ((big (by norm_num)).trans early) _

end
end Gacs.Paper.Frontier.Stage.Support
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.side_loss
