module

public import Middle22.ElderFall
public import Middle22.OrphanEnd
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

/-! A birth in the band. The donor was a member at the read, had seen its side open at its own last call, so its load
stays for the window. It lives for 30 dwells more. The child starts with one unit of load more and keeps it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

/-- A birth of pitch k at b through its neighbour m in direction dir. -/
structure Gift (e : j.RecoveryWindow) (v T : Time) (k m : ℕ) (dir : Bool) (u b : Time) : Prop where
  back : b < u+j.s.high
  first : u < b
  live : member j.A (Seventeen.baseAt j.A e.y m) u
  free : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y m) u)).decaying = false
  meet : j.contact (Seventeen.baseAt j.A e.y k) dir b
  empty : ∀ z, u ≤ z → z < b → ¬member j.A (Seventeen.baseAt j.A e.y k) z
  stands : ∀ z, u ≤ z → z ≤ b+30*j.s.high → z ≤ T → member j.A (Seventeen.baseAt j.A e.y m) z
  rises : ∀ t, b ≤ t → t ≤ dusk55 j v → (∀ z ∈ Set.Icc b t, member j.A (Seventeen.baseAt j.A e.y k) z) →
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).healing.val =
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y m) u)).healing.val+1
  keeps : ∀ t, u ≤ t → t ≤ dusk55 j v → (∀ z ∈ Set.Icc u t, member j.A (Seventeen.baseAt j.A e.y m) z) →
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y m) t)).healing.val =
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y m) u)).healing.val
  calm : ∀ z, b ≤ z → z < b+2*j.s.high → z ≤ dusk55 j v →
    (∀ y ∈ Set.Icc b z, member j.A (Seventeen.baseAt j.A e.y k) y) →
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).dying.self = false

theorem window_release (h : t ≤ s+((3090000:ℕ):Time)*j.s.high) :
    t < s+(Control.releaseDelay:Time)*j.A.M.P.lower := by
  refine h.trans_lt (add_lt_add_right ?_ s)
  have paid : 402*j.s.high ≤ 403*j.s.low := by
    unfold Level.high Level.low
    exact_mod_cast j.s.plan.lock_cost j.s.n
  have lo : 0 < j.s.low := j.M.P.pos
  have big : ((3200000:ℕ):Time) ≤ (Control.releaseDelay:Time) := by exact_mod_cast release_long
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right big zero_le)
  change _ < ((3200000:ℕ):Time)*j.s.low
  simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast,
    NNReal.coe_zero] at paid lo ⊢
  push_cast
  linarith

theorem dusk_near (h : dawn j v ≤ s) (t₁ : t ≤ dusk55 j v) : t ≤ s+((3090000:ℕ):Time)*j.s.high := by
  refine t₁.trans (le_trans ?_ (add_le_add_left h _))
  unfold dusk55 dawn
  rw [add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) (Td : T ≤ dusk55 j v) (gd : dawn j v+j.s.high ≤ g)
  (loyal : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
include q f init big lane seen Td gd loyal

theorem Urgent.gift {x : Time} (on : k < j.s.Q) (on' : m < j.s.Q)
    (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m)
    (gx : g+133*j.s.high ≤ x) (xT : x ≤ T) (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x) :
    e.Gift v T k m dir u x := by
  have ll := lane.l
  have hh := lane.h
  have low : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
  have new : member j.A (Seventeen.baseAt j.A e.y k) x := grant.held x ⟨le_rfl,le_rfl⟩
  obtain ⟨latent,-,can,wish,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : g+132*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (gx.trans grant.short.le))
    ring
  have gu' : g ≤ u := le_self_add.trans gu
  have ux := grant.before
  have ud : u ≤ dusk55 j v := (ux.le.trans xT).trans Td
  have xd : x ≤ dusk55 j v := xT.trans Td
  have du : dawn j v ≤ u := le_self_add.trans (gd.trans gu')
  have meet := (grant.parent j.ground (j.protocol f)
    (tests_narrow (q.early_tests on (xd.trans (dusk_room55 j v))) (low.trans gu') le_rfl) ux le_rfl).2
  rw [eq] at can wish
  have there : member j.A (Seventeen.baseAt j.A e.y m) u := (actor_kind _).symm.trans can.1
  have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind.live := by
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind = .member from there]; trivial
  refine ⟨grant.short,ux,there,can.2.2.2.2.1,meet,fun z uz zx no => ?_,fun z uz zs zT => ?_,fun t xt td stay => ?_,fun t ut td stay => ?_,
    fun z xz zx zd stay => ?_⟩
  · unfold member at no
    rw [grant.born.2.2.2 z ⟨uz,zx⟩,latent] at no
    exact Kind.noConfusion no
  · by_cases band : r.L ≤ m ∧ m < r.R
    · refine q.lives55 f init big lane seen Td gd loyal band.1 band.2 gu' uz zT ?_ there can.2.2.2.2.2.2.1
      refine zs.trans_lt ((add_lt_add_left grant.short _).trans_le (le_trans (le_of_eq ?_)
        (stride (show (31:Time) ≤ 42 by norm_num) u)))
      change u+j.s.high+30*j.s.high = _
      ring
    exact q.outer55 seen on' (by omega) (du.trans uz) (zT.trans Td)
  · have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) x t := ⟨j.ground,xt,stay,fun z h =>
      (q.early_tests on (td.trans (dusk_room55 j v))).check (.inl rfl) ((low.trans gu').trans (ux.le.trans h.1)) h.2⟩
    have := run.grant j.clearClock (j.protocol f) grant.started grant.born
      (window_release (dusk_near (du.trans ux.le) td))
    rw [eq] at this
    exact this
  · have run : MemberRun j.A (Seventeen.baseAt j.A e.y m) u t := ⟨j.ground,ut,stay,fun z h =>
      (q.early_tests on' (td.trans (dusk_room55 j v))).check (.inl rfl) ((low.trans gu').trans h.1) h.2⟩
    obtain ⟨s',su,us,made⟩ := recent_input j.ground
      (Support.inspect (q.early_tests on' (ud.trans (dusk_room55 j v))) (low.trans gu') le_rfl) act (by
        refine le_trans ?_ (le_add_self.trans gu)
        exact le_mul_of_one_le_left zero_le (by norm_num))
    have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y m) s')
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y m) u)).2 := j.physical (atTime j.A.h s') _ _ made
    have ann := wish_read rule (by
      intro no
      exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
    have was : member j.A (Seventeen.baseAt j.A e.y m) s' := ann.1.2.1
    have ex := ann.1.1
    have gs : g ≤ s' := by
      refine le_self_add.trans (le_of_add_le_add_right (a:=2*j.s.high) (?_ : g+130*j.s.high+2*j.s.high ≤ _))
      exact le_trans (le_of_eq (by ring)) (gu.trans us.le)
    have test : guard j.M j.A.h (Seventeen.baseAt j.A e.y m) s' true :=
      (q.early_tests on' (ud.trans (dusk_room55 j v))).check (.inl rfl) (low.trans gs) su.le
    have see : anyExposed (readAt j.fields (Seventeen.baseAt j.A e.y m) s') := by
      obtain ⟨live,un,leg⟩ := ex
      refine ⟨!dir,live,fun q => ?_,leg⟩
      have pair := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground test (read_link q)
      exact un pair.1
    obtain ⟨-,full⟩ := call_loads made (by
      rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) s')).kind = .member from was]; trivial) act (.inl see)
    exact congrArg Fin.val (load_keeps run full (dusk_near du td))
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) x z := ⟨j.ground,xz,stay,fun y h =>
    (q.early_tests on (zd.trans (dusk_room55 j v))).check (.inl rfl) ((low.trans gu').trans (ux.le.trans h.1)) h.2⟩
  have := LifeRules.calm (actualLives j) (j.protocol f).ratio grant.born.1 latent run zx
  exact this
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.gift
