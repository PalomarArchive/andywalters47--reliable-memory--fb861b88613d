module

public import Middle22.World
public import Middle22.Chain
public import Middle22.LastCall
public import Mine.ChainInput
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

/-! What the rule "a cell on its last count does not raise the depth of its neighbour" buys. A chain read off the stored
depth can then be read so early that no pitch in it is between its last read and its loss. So the snapped births do not
occur, and every late birth is anchored unless an original member retires. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ}

/-- A read of a neighbour on its last count does not raise the stored depth. -/
def Lends (j : Stage p d) : Prop :=
  ∀ {x : ℤ} {u t : Time} {dir : Bool}, viewed j.A x t → producedAt j.A x u t → (atCell j.A ⟨x,t⟩).kind.live →
    1 < depthAt j.A x t dir → j.dieLeft (near j.A x dir) u = 1 → depthAt j.A x t dir ≤ depthAt j.A x u dir

variable {j : Stage p d} {x : ℤ} {c i r s t u v w z : Time}

/-- A member that survives its last count has a long timer again. -/
theorem spent_resets (made : producedAt j.A x i r) (old : member j.A x i) (new : member j.A x r)
    (one : j.dieLeft x i = 1) : j.dieLeft x r ≠ 1 := by
  have act : Control.Follows (j.readControl x i) (j.cell (j.A.h x r)).2 := j.physical (atTime j.A.h i) x _ made
  have l : (j.readControl x i).center.2.kind.live := by
    rw [show (j.readControl x i).center.2.kind = .member from old]; trivial
  have m : (j.cell (j.A.h x r)).2.kind.live := by
    rw [show (j.cell (j.A.h x r)).2.kind = .member from new]; trivial
  have h := (act.survivor l m).1
  have one' : Fourteen.left (j.readControl x i).center.2.death = 1 := one
  rw [Control.timerOut] at h
  intro bad
  change Fourteen.left (j.cell (j.A.h x r)).2.death = 1 at bad
  split at h
  · have := Fourteen.drops _ (by decide) h
    omega
  rw [←Option.some.inj h] at bad
  revert bad
  decide

/-- So it is on its last count for less than two dwells. -/
theorem spent_short (run : MemberRun j.A x c z) (flat : ∀ w ∈ Set.Ioc c z, ¬switch j.A.h x w)
    (one : j.dieLeft x c = 1) : z < c+2*j.s.high := by
  by_contra! long
  obtain ⟨i,r,hit,hr,ei,er⟩ := still_call run long flat
  have mc := run.live c ⟨le_rfl,run.first⟩
  have mi : member j.A x i := by unfold member at mc ⊢; rwa [ei]
  have mr : member j.A x r := by unfold member at mc ⊢; rwa [er]
  exact spent_resets hit.called mi mr (by unfold dieLeft at one ⊢; rwa [ei]) (by unfold dieLeft at one ⊢; rwa [er])
end
end Gacs.Paper.Frontier.Stage


namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (Td : T ≤ dusk55 j v) (gd : dawn j v+j.s.high ≤ g)
include q f init big Td gd

/-- One step back along the stored depth. If the neighbour was on its last count, the reader was as deep before. -/
theorem Urgent.raw_link (lends : j.Lends) {dir : Bool} (on : k < j.s.Q) (on' : m < j.s.Q)
    (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m)
    (lo : g+2*j.s.high ≤ s) (hi : s ≤ T) (live : member j.A (Seventeen.baseAt j.A e.y k) s)
    (deep : n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) s dir) :
    ∃ u < s, s < u+2*j.s.high ∧ (atCell j.A ⟨Seventeen.baseAt j.A e.y k,s⟩).kind.live ∧ member j.A (Seventeen.baseAt j.A e.y k) u ∧
      member j.A (Seventeen.baseAt j.A e.y m) u ∧ j.contact (Seventeen.baseAt j.A e.y k) dir u ∧
      n < depthAt j.A (Seventeen.baseAt j.A e.y m) u dir ∧
      (j.dieLeft (Seventeen.baseAt j.A e.y m) u = 1 → n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) u dir) := by
  have hi' := hi.trans Td
  have low : v+45560*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans (le_self_add.trans gd)
  have test₀ := q.early_tests on (hi'.trans (dusk_room55 j v))
  have test₁ := q.early_tests on' (hi'.trans (dusk_room55 j v))
  have warm : j.A.M.P.upper ≤ s := by
    refine le_trans ?_ (le_add_self.trans lo)
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have act : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,s⟩).kind.live := by
    change (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) s)).kind.live
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) s)).kind = .member from live]
    trivial
  obtain ⟨u,us,su,made,far,sib,inner⟩ := Seventeen.watched j.ground (actualStrict j).watch
    (Support.inspect test₀ (low.trans (le_self_add.trans lo)) le_rfl) act warm deep
  have gu : g ≤ u := le_of_add_le_add_right (lo.trans su.le)
  have here : member j.A (Seventeen.baseAt j.A e.y k) u := by
    by_contra no
    rcases (j.protocol f).table.switch _ _ (Gap15.Table.vertical made sib.1 act) with b₁|b₁
    · exact no (b₁.1.trans live)
    exact (q.old_young55 f init big on hi' u (low.trans gu) us.le no sib.1).ne (Fifteen.finish_survives b₁ act).1
  have there : member j.A (Seventeen.baseAt j.A e.y m) u := by
    have back : near j.A (Seventeen.baseAt j.A e.y m) (!dir) = Seventeen.baseAt j.A e.y k := by
      rw [←eq,opposite_pitch]
    have claim := actual_peer (j:= !dir) test₁ j.ground (j.protocol f).table (low.trans gu) us.le
      (q.old_young55 f init big on' hi')
    rw [back,Bool.not_not] at claim
    rw [eq] at sib
    exact claim here inner sib
  refine ⟨u,us,su,act,here,there,sib,by rwa [eq] at far,fun spent => ?_⟩
  exact deep.trans_le (lends (Support.inspect test₀ (low.trans (le_self_add.trans lo)) le_rfl) made act
    (lt_of_le_of_lt (Nat.le_add_left 1 n) deep) (by rwa [eq]))

/-- No loss of the pitch is under way at z: it is not between a last read and the loss that follows. -/
def firm (e : j.RecoveryWindow) (r : Rims j.s) (v T : Time) (n : ℕ) (z : Time) : Prop :=
  ∀ {t w}, e.CentreLoss r v T n t w → t ≤ z → ¬z < w

/-- The step back can be read at a date where no loss of the neighbour is under way. -/
theorem Urgent.awake_link (lane : e.Bay r) (lends : j.Lends) {dir : Bool} (on : k < j.s.Q) (on' : m < j.s.Q)
    (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m)
    (lo : g+6*j.s.high ≤ s) (hi : s ≤ T) (live : member j.A (Seventeen.baseAt j.A e.y k) s)
    (deep : n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) s dir) :
    ∃ u < s, s < u+6*j.s.high ∧ member j.A (Seventeen.baseAt j.A e.y k) u ∧
      member j.A (Seventeen.baseAt j.A e.y m) u ∧ j.contact (Seventeen.baseAt j.A e.y k) dir u ∧
      n < depthAt j.A (Seventeen.baseAt j.A e.y m) u dir ∧ e.firm r v T m u := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide {s t : Time} (st : s ≤ t) (z : Time) : z+s*j.s.high ≤ z+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  obtain ⟨u,us,su,-,mk,mm,meet,far,keep⟩ := q.raw_link f init big Td gd lends on on' eq
    ((wide (by norm_num) g).trans lo) hi live deep
  by_cases calm : e.firm r v T m u
  · exact ⟨u,us,su.trans_le (wide (by norm_num) u),mk,mm,meet,far,calm⟩
  unfold firm at calm
  push Not at calm
  obtain ⟨t,w,loss,tu,uw⟩ := calm
  have same := loss.act.held u tu uw
  have spent : j.dieLeft (Seventeen.baseAt j.A e.y m) u = 1 := by
    unfold dieLeft; rw [same]; exact (q.loss_ready55 lane Td loss).1
  have gu : g+4*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (lo.trans su.le)); ring
  have low : v+45560*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans (le_self_add.trans gd)
  have uT := us.le.trans hi
  have test := q.early_tests on' ((uT.trans Td).trans (dusk_room55 j v))
  have young := q.old_young55 f init big on' (uT.trans Td)
  -- the date o at which the neighbour came to its last count
  obtain ⟨o,ou,sw,eo,top⟩ := Gacs.Paper.Thirteen.latest j.ground.regular.right j.ground.regular.finite
    (Seventeen.baseAt j.A e.y m) u
  have flat (z) (oz : o < z) (zu : z ≤ u) : ¬switch j.A.h (Seventeen.baseAt j.A e.y m) z :=
    fun h => (top z zu h).not_gt oz
  have const (z) (oz : o ≤ z) (zu : z ≤ u) : j.A.h (Seventeen.baseAt j.A e.y m) z = j.A.h (Seventeen.baseAt j.A e.y m) u := by
    by_contra ne
    obtain ⟨b,h₁,h₂,h₃⟩ := change_between j.ground.regular.right zu (Ne.symm ne)
    exact flat b (oz.trans_lt h₁) h₂ h₃
  have as (z) (oz : o ≤ z) (zu : z ≤ u) : member j.A (Seventeen.baseAt j.A e.y m) z ∧
      j.dieLeft (Seventeen.baseAt j.A e.y m) z = 1 := by
    have h := const z oz zu
    refine ⟨?_,?_⟩
    · unfold member at mm ⊢; rwa [h]
    unfold dieLeft at spent ⊢; rwa [h]
  have uo : u < o+2*j.s.high := by
    by_contra! long
    let z := max o g
    have gz : g ≤ z := le_max_right _ _
    have oz : o ≤ z := le_max_left _ _
    have zu : z ≤ u := max_le ou (le_self_add.trans gu)
    have run : MemberRun j.A (Seventeen.baseAt j.A e.y m) z u :=
      ⟨j.ground,zu,fun y hy => (as y (oz.trans hy.1) hy.2).1,
        fun y hy => test.check (.inl rfl) (low.trans (gz.trans hy.1)) hy.2⟩
    have := spent_short run (fun y hy => flat y (oz.trans_lt hy.1) hy.2) (as z oz zu).2
    rcases max_choice o g with h|h
    · exact (h ▸ this : u < o+2*j.s.high).not_ge long
    exact (this.trans_le ((show z = g from h) ▸ wide (show (2:Time) ≤ 4 by norm_num) g)).not_ge gu
  have go : g+2*j.s.high ≤ o := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans uo.le)); ring
  have so : s < o+4*j.s.high := by
    refine su.trans ((add_lt_add_left uo _).trans_le (le_of_eq ?_)); ring
  -- the reader was as deep at a date b whose read came before o
  have early : ∃ b, o ≤ b ∧ b ≤ u ∧ member j.A (Seventeen.baseAt j.A e.y k) b ∧
      n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) b dir ∧
      ∀ z, o ≤ z → z < b → ¬(member j.A (Seventeen.baseAt j.A e.y k) z ∧
        n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) z dir) := by
    by_cases now : member j.A (Seventeen.baseAt j.A e.y k) o ∧ n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) o dir
    · exact ⟨o,le_rfl,ou,now.1,now.2,fun z h₁ h₂ => (h₂.not_ge h₁).elim⟩
    obtain ⟨b,ob,bu,-,yes,no⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
      (P:=fun y => ¬((j.A.F y).kind = .member ∧ n+1 < ((j.A.F y).depth dir).val))
      j.ground.regular.right j.ground.regular.finite ou now (not_not.mpr ⟨mk,keep spent⟩)
    exact ⟨b,ob.le,bu,(not_not.mp yes).1,(not_not.mp yes).2,no⟩
  obtain ⟨b,ob,bu,mb,db,first⟩ := early
  obtain ⟨u',ub,bu',-,mk',mm',meet',far',keep'⟩ := q.raw_link f init big Td gd lends on on' eq
    (go.trans ob) (bu.trans uT) mb db
  have uo' : u' < o := by
    by_contra! late
    exact first u' late ub ⟨mk',keep' (as u' late (ub.le.trans bu)).2⟩
  have ou' : o < u'+2*j.s.high := ob.trans_lt bu'
  refine ⟨u',ub.trans_le (bu.trans us.le),so.trans ((add_lt_add_left ou' _).trans_le (le_of_eq (by ring))),
    mk',mm',meet',far',?_⟩
  intro t' w' loss' tu' uw'
  rcases lt_or_ge o w' with ow|wo
  · exact loss'.act.stable o (tu'.trans_lt uo') ow sw
  have gu' : g ≤ u' := le_of_add_le_add_right (go.trans ou'.le)
  have gw : g ≤ w' := gu'.trans uw'.le
  obtain ⟨-,-,b',wb,bo,-,run,-,full⟩ := reborn f (tests_narrow test (low.trans gu') ou)
    (young_narrow young (low.trans gu') ou) (as o le_rfl ou).1 uw'.le wo loss'.gone
  have := last_margin run full.ge (as o le_rfl ou).2
  have := (this.trans ou').trans_le (add_le_add_left (uw'.le.trans wb.le) _)
  exact absurd (lt_of_add_lt_add_left this) (not_lt.mpr (mul_le_mul_of_nonneg_right (by norm_num) zero_le))

/-- The stored depth to the right as a chain of links, each read at most six dwells before the one before it. -/
theorem Urgent.awake_right_dates (lane : e.Bay r) (lends : j.Lends) (hh : r.R < j.s.Q) (N : ℕ) : ∀ k s, k+N = r.R → g+((N:ℕ):Time)*(6*j.s.high) ≤ s →
    s ≤ T → member j.A (Seventeen.baseAt j.A e.y k) s → N < depthAt j.A (Seventeen.baseAt j.A e.y k) s true →
    ∃ c : ℕ → Time, ∀ m, k ≤ m → m < r.R → (e.tied m (c m) ∧ e.firm r v T (m+1) (c m)) ∧ g ≤ c m ∧ c m ≤ s ∧ (m = k → s ≤ c m+6*j.s.high) ∧
      (m+1 < r.R → c (m+1) ≤ c m ∧ c m ≤ c (m+1)+6*j.s.high) := by
  induction N with
  | zero => intro k s kr _ _ _ _; exact ⟨fun _ => s,fun m km mr => by omega⟩
  | succ N ih =>
    intro k s kr lo sT live deep
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    obtain ⟨u,us,su,here,there,meet,far,up⟩ := q.awake_link f init big Td gd lane lends (k:=k) (m:=k+1) (by omega) (by omega)
      (forward_site j.A e.y k) ((add_le_add_left le_self_add _).trans lo) sT live deep
    have gu : g+((N:ℕ):Time)*(6*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans su.le)
    obtain ⟨c,hc⟩ := ih (k+1) u (by omega) gu (us.le.trans sT) there far
    refine ⟨fun m => if m = k then u else c m,fun m km mr => ?_⟩
    rcases eq_or_lt_of_le km with rfl|lt
    · simp only [ite_true]
      refine ⟨⟨⟨here,there,joint_contact.mpr meet⟩,up⟩,le_self_add.trans gu,us.le,fun _ => su.le,fun more => ?_⟩
      obtain ⟨-,-,x,y,-⟩ := hc (k+1) le_rfl more
      rw [ite_eq_right (by omega)]
      exact ⟨x,y rfl⟩
    obtain ⟨x₁,x₂,x₃,-,x₅⟩ := hc m lt mr
    beta_reduce
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨x₁,x₂,x₃.trans us.le,fun h => by omega,x₅⟩

/-- The same to the left. The link m joins the pitches m and m+1. -/
theorem Urgent.awake_left_dates (lane : e.Bay r) (lends : j.Lends) (ll : 0 < r.L) (N : ℕ) : ∀ k s, k < j.s.Q → k+1 = r.L+N →
    g+((N:ℕ):Time)*(6*j.s.high) ≤ s → s ≤ T → member j.A (Seventeen.baseAt j.A e.y k) s →
    N < depthAt j.A (Seventeen.baseAt j.A e.y k) s false →
    ∃ c : ℕ → Time, ∀ m, r.L ≤ m+1 → m < k → (e.tied m (c m) ∧ e.firm r v T m (c m)) ∧ g ≤ c m ∧ c m ≤ s ∧ (m+1 = k → s ≤ c m+6*j.s.high) ∧
      (r.L ≤ m → c (m-1) ≤ c m ∧ c m ≤ c (m-1)+6*j.s.high) := by
  induction N with
  | zero => intro k s _ kl _ _ _ _; exact ⟨fun _ => s,fun m ml mk => by omega⟩
  | succ N ih =>
    intro k s on kl lo sT live deep
    obtain ⟨k,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    obtain ⟨u,us,su,here,there,meet,far,up⟩ := q.awake_link f init big Td gd lane lends (k:=k+1) (m:=k) on (by omega)
      (prior_site j.A e.y k) ((add_le_add_left le_self_add _).trans lo) sT live deep
    have gu : g+((N:ℕ):Time)*(6*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans su.le)
    obtain ⟨c,hc⟩ := ih k u (by omega) (by omega) gu (us.le.trans sT) there far
    refine ⟨fun m => if m = k then u else c m,fun m ml mk => ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp mk) with rfl|lt
    · simp only [ite_true]
      refine ⟨⟨⟨there,here,joint_back.mpr meet⟩,up⟩,le_self_add.trans gu,us.le,fun _ => su.le,fun more => ?_⟩
      obtain ⟨-,-,x,y,-⟩ := hc (m-1) (by omega) (by omega)
      rw [ite_eq_right (by omega)]
      exact ⟨x,y (by omega)⟩
    obtain ⟨x₁,x₂,x₃,-,x₅⟩ := hc m ml lt
    beta_reduce
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨x₁,x₂,x₃.trans us.le,fun h => by omega,x₅⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
