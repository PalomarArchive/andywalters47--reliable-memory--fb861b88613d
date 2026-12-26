module

public import Middle22.AwakeChain
public import Middle22.OrphanBand
public import Bind22.WallWorld
public import Middle22.World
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

/-! A stored depth counts pitches of the row, so a deep member is far from the end of the row on that side, and no
birth comes from a donor with fewer than 21 pitches behind it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- There are N more pitches of the row beyond k in direction dir. -/
def roomy_w (s : Level) (k : ℕ) (dir : Bool) (N : ℕ) : Prop := if dir then k+N < s.Q else N ≤ k

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
include q f init big clear seen Td clean gd

/-- A member with stored depth above one is not at the end of the row on that side. -/
theorem Urgent.deep_onward_w (on : k < j.s.Q) (lo : g+2*j.s.high ≤ s) (hi : s ≤ T)
    (live : member j.A (Seventeen.baseAt j.A e.y k) s)
    (deep : 1 < depthAt j.A (Seventeen.baseAt j.A e.y k) s dir) : onward j.s k dir := by
  have hi' := hi.trans Td
  have low : v+45560*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans (le_self_add.trans gd)
  have test₀ := q.early_tests on (hi'.trans (dusk_room55 j v))
  have warm : j.A.M.P.upper ≤ s := by
    refine le_trans ?_ (le_add_self.trans lo)
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have act : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,s⟩).kind.live := by
    change (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) s)).kind.live
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) s)).kind = .member from live]
    trivial
  obtain ⟨u,us,su,made,-,sib,inner⟩ := Seventeen.watched (n:=0) j.ground (actualStrict j).watch
    (Support.inspect test₀ (low.trans (le_self_add.trans lo)) le_rfl) act warm deep
  have gu : g ≤ u := le_of_add_le_add_right (lo.trans su.le)
  have here : member j.A (Seventeen.baseAt j.A e.y k) u := by
    by_contra no
    rcases (j.protocol f).table.switch _ _ (Gap15.Table.vertical made sib.1 act) with b₁|b₁
    · exact no (b₁.1.trans live)
    exact (q.old_young55 f init big on hi' u (low.trans gu) us.le no sib.1).ne (Fifteen.finish_survives b₁ act).1
  exact (q.wall_inner_w f clear seen Td clean on ((eve_dawn_w j v).trans (le_self_add.trans (gd.trans gu)))
    (us.le.trans hi) here dir).mp inner

/-- A member with stored depth above N+1 has N+1 pitches of the row beyond it. -/
theorem Urgent.deep_room_w (lends : j.Lends) (N : ℕ) : ∀ k s, k < j.s.Q → g+((N+1:ℕ):Time)*(2*j.s.high) ≤ s → s ≤ T →
    member j.A (Seventeen.baseAt j.A e.y k) s → N+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) s dir →
    roomy_w j.s k dir (N+1) := by
  induction N with
  | zero =>
    intro k s on lo hi live deep
    have := q.deep_onward_w f init big clear seen Td clean gd on (by simpa using lo) hi live deep
    cases dir <;> simp only [onward,roomy_w,Bool.false_eq_true,ite_false,ite_true] at this ⊢ <;> omega
  | succ N ih =>
    intro k s on lo hi live deep
    have step : ((N+1+1:ℕ):Time)*(2*j.s.high) = ((N+1:ℕ):Time)*(2*j.s.high)+2*j.s.high := by push_cast; ring
    rw [step,←add_assoc] at lo
    have lo₂ : g+2*j.s.high ≤ s := (add_le_add_left le_self_add _).trans lo
    have off := q.deep_onward_w f init big clear seen Td clean gd on lo₂ hi live
      (lt_of_le_of_lt (by omega) deep)
    obtain ⟨u,us,su,-,-,mm,-,far,-⟩ := q.raw_link f init big Td gd lends on (walk_on_w on off) (beside_walk_w off)
      lo₂ hi live deep
    have := ih _ u (walk_on_w on off) (le_of_add_le_add_right (lo.trans su.le)) (us.le.trans hi) mm far
    cases dir <;> simp only [onward,roomy_w,Support.walk,Bool.false_eq_true,ite_false,ite_true] at this off ⊢ <;> omega

/-- A birth after g+133 comes from a donor in the row with at least 21 pitches behind it. -/
theorem Urgent.born_room_w (lends : j.Lends) (on : k < j.s.Q) (gx : g+133*j.s.high ≤ x) (xT : x ≤ T)
    (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x) : roomy_w j.s k dir 22 := by
  have low : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
  have new : member j.A (Seventeen.baseAt j.A e.y k) x := grant.held x ⟨le_rfl,le_rfl⟩
  obtain ⟨-,-,can,wish,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : g+132*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (gx.trans grant.short.le))
    ring
  have gu' : g ≤ u := le_self_add.trans gu
  have ux := grant.before
  have xd : x ≤ dusk55 j v := xT.trans Td
  have ud : u ≤ dusk55 j v := ux.le.trans xd
  have du : dawn j v ≤ u := le_self_add.trans (gd.trans gu')
  have meet := (grant.parent j.ground (j.protocol f)
    (tests_narrow (q.early_tests on (xd.trans (dusk_room55 j v))) (low.trans gu') le_rfl) ux le_rfl).2
  have inn := grant.inward_w j.ground (j.protocol f)
    (tests_narrow (q.early_tests on (xd.trans (dusk_room55 j v))) (low.trans gu') le_rfl) ux le_rfl
  have off : onward j.s k dir := q.grant_onward_w f clear seen Td clean on ((eve_dawn_w j v).trans (du.trans ux.le)) xT new inn
  have on' := walk_on_w on off
  rw [beside_walk_w off] at can wish
  have there : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u := (actor_kind _).symm.trans can.1
  have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).kind.live := by
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).kind = .member from there]; trivial
  obtain ⟨s',su,us,made⟩ := recent_input j.ground
    (Support.inspect (q.early_tests on' (ud.trans (dusk_room55 j v))) (low.trans gu') le_rfl) act (by
      refine le_trans ?_ (le_add_self.trans gu)
      exact le_mul_of_one_le_left zero_le (by norm_num))
  have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s')
    (j.cell (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).2 := j.physical (atTime j.A.h s') _ _ made
  have ann := wish_read rule (by
    intro no
    exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
  have deep : 21 < depthAt j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s' dir := by
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have gs : g+130*j.s.high ≤ s' := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans us.le))
    ring
  have lo : g+((20+1:ℕ):Time)*(2*j.s.high) ≤ s' := by
    refine le_trans ?_ gs
    rw [←mul_assoc]
    exact stride (by norm_num) g
  have := q.deep_room_w f init big clear seen Td clean gd lends 20 _ s' on' lo ((su.le.trans ux.le).trans xT) ann.1.2.1 deep
  cases dir <;> simp only [onward,roomy_w,Support.walk,Bool.false_eq_true,ite_false,ite_true] at this off ⊢ <;> omega
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
