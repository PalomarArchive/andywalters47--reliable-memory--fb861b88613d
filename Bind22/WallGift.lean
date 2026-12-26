module

public import Middle22.ElderToll
public import Bind22.WallDeep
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

/-! Gifts, the link behind a donor, and the fate of the donor of a lost refill, in a band that may reach an end of the
row. -/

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

theorem walk_turn_w (off : onward j.s k dir) : Support.walk (!dir) (Support.walk dir k 1) 1 = k := by
  cases dir <;> simp only [onward,Support.walk,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
    at off ⊢ <;> omega

theorem onward_turn_w (on : k < j.s.Q) (off : onward j.s k dir) : onward j.s (Support.walk dir k 1) (!dir) := by
  cases dir <;> simp only [onward,Support.walk,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
    at off ⊢ <;> omega

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
include q f init big clear seen Td clean

/-- Whatever a member of the row is linked to, on a side where the row goes on, is a member. -/
theorem Urgent.wall_peer_w (on : m < j.s.Q) (off : onward j.s m side) (lo : dawn j v ≤ z) (hi : z ≤ T)
    (live : member j.A (Seventeen.baseAt j.A e.y m) z)
    (meet : j.contact (Seventeen.baseAt j.A e.y m) side z) :
    member j.A (Seventeen.baseAt j.A e.y (Support.walk side m 1)) z := by
  have on' := walk_on_w on off
  have eq := beside_walk_w (j:=j) (x:=e.y) off
  have zd := hi.trans Td
  have ow := zd.trans (dusk_room55 j v)
  have lo' : v+51190*j.s.high ≤ z := (dawn_late j v).trans lo
  have here : ¬endCell side (j.markAt (Seventeen.baseAt j.A e.y m) z).toHead :=
    (q.wall_inner_w f clear seen Td clean on ((eve_dawn_w j v).trans lo) hi live side).mpr off
  by_contra no
  unfold contact at meet
  rw [eq] at meet
  have lx := (q.row_tests on ow).legal j.ground (j.protocol f).table (.inl rfl) lo' le_rfl meet.1
  have ly := (q.row_tests on' ow).legal j.ground (j.protocol f).table (.inl rfl) lo' le_rfl meet.2.1
  have step : place (j.occupant (Seventeen.baseAt j.A e.y (Support.walk side m 1)) z) =
      place (j.occupant (Seventeen.baseAt j.A e.y m) z)+sign side := by
    rcases meet.2.2.1 with g|g
    · exact (Twelve.boundary side _ _ g.2.1).mpr here
    exact g.address
  have old := (mixed_ages lx ly meet step live no).2
  have young := q.after_clearance f init big on' ⟨lo',ow⟩ no meet.2.1
  exact ((Nat.le_add_right _ _).trans_lt young).ne old

omit init big clean in
/-- The link beyond a donor outside the band, away from the child. -/
theorem Urgent.wall_rear_w (kl : r.L ≤ k) (kr : k < r.R) (room : roomy_w j.s k dir 2) (lo : dawn j v ≤ z) (hi : z ≤ T)
    (off : Support.walk dir k 1 < r.L ∨ r.R ≤ Support.walk dir k 1) :
    j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) dir z := by
  have zd := hi.trans Td
  have cv : c ≤ dawn j v := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (dawn_late j v))))
  have link {n : ℕ} (on : n+1 < j.s.Q) (off : n+1 < r.L ∨ r.R ≤ n) : joint j.A e.y z n :=
    q.held_joint f clear on off ⟨cv.trans lo,(zd.trans (dusk_room55 j v)).trans q.room.le⟩
      (fun n o u y => seen n o u ⟨y.1,y.2.trans zd⟩)
  have ins := r.inside
  cases dir
  · simp only [roomy_w,Support.walk,Bool.false_eq_true,ite_false] at off room ⊢
    obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    exact joint_back.mp (link (n:=n) (by omega) (by omega))
  simp only [roomy_w,Support.walk,ite_true] at off room ⊢
  exact joint_contact.mp (link (n:=k+1) (by omega) (by omega))

include calm gd old in
/-- The gift behind a birth in the row after g+133. -/
theorem Urgent.wall_gift_w (on : k < j.s.Q) (off : onward j.s k dir)
    (gx : g+133*j.s.high ≤ x) (xT : x ≤ T) (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x) :
    e.Gift v T k (Support.walk dir k 1) dir u x := by
  have on' := walk_on_w on off
  have eq := beside_walk_w (j:=j) (x:=e.y) off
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
  have there : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u := (actor_kind _).symm.trans can.1
  have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).kind.live := by
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).kind = .member from there]; trivial
  refine ⟨grant.short,ux,there,can.2.2.2.2.1,meet,fun z uz zx no => ?_,fun z uz zs zT => ?_,fun t xt td stay => ?_,
    fun t ut td stay => ?_,fun z xz zx zd stay => ?_⟩
  · unfold member at no
    rw [grant.born.2.2.2 z ⟨uz,zx⟩,latent] at no
    exact Kind.noConfusion no
  · by_cases band : r.L ≤ Support.walk dir k 1 ∧ Support.walk dir k 1 < r.R
    · refine q.wall_lives_w f init big clear seen Td clean calm gd old band.1 band.2 gu' uz zT ?_ there
        can.2.2.2.2.2.2.1
      refine zs.trans_lt ((add_lt_add_left grant.short _).trans_le (le_trans (le_of_eq ?_)
        (stride (show (31:Time) ≤ 42 by norm_num) u)))
      change u+j.s.high+30*j.s.high = _
      ring
    exact q.held_outer seen on' (by omega) (du.trans uz) (zT.trans Td)
  · have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) x t := ⟨j.ground,xt,stay,fun z h =>
      (q.early_tests on (td.trans (dusk_room55 j v))).check (.inl rfl) ((low.trans gu').trans (ux.le.trans h.1)) h.2⟩
    have := run.grant j.clearClock (j.protocol f) grant.started grant.born
      (window_release (dusk_near (du.trans ux.le) td))
    rw [eq] at this
    exact this
  · have run : MemberRun j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u t := ⟨j.ground,ut,stay,fun z h =>
      (q.early_tests on' (td.trans (dusk_room55 j v))).check (.inl rfl) ((low.trans gu').trans h.1) h.2⟩
    obtain ⟨s',su,us,made⟩ := recent_input j.ground
      (Support.inspect (q.early_tests on' (ud.trans (dusk_room55 j v))) (low.trans gu') le_rfl) act (by
        refine le_trans ?_ (le_add_self.trans gu)
        exact le_mul_of_one_le_left zero_le (by norm_num))
    have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s')
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).2 := j.physical (atTime j.A.h s') _ _ made
    have ann := wish_read rule (by
      intro no
      exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
    have was : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s' := ann.1.2.1
    have ex := ann.1.1
    have gs : g ≤ s' := by
      refine le_self_add.trans (le_of_add_le_add_right (a:=2*j.s.high) (?_ : g+130*j.s.high+2*j.s.high ≤ _))
      exact le_trans (le_of_eq (by ring)) (gu.trans us.le)
    have test : guard j.M j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s' true :=
      (q.early_tests on' (ud.trans (dusk_room55 j v))).check (.inl rfl) (low.trans gs) su.le
    have see : anyExposed (readAt j.fields (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s') := by
      obtain ⟨live,un,leg⟩ := ex
      refine ⟨!dir,live,fun q => ?_,leg⟩
      have pair := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground test (read_link q)
      exact un pair.1
    obtain ⟨-,full⟩ := call_loads made (by
      rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s')).kind = .member from was]; trivial)
      act (.inl see)
    exact congrArg Fin.val (load_keeps run full (dusk_near du td))
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) x z := ⟨j.ground,xz,stay,fun y h =>
    (q.early_tests on (zd.trans (dusk_room55 j v))).check (.inl rfl) ((low.trans gu').trans (ux.le.trans h.1)) h.2⟩
  have := LifeRules.calm (actualLives j) (j.protocol f).ratio grant.born.1 latent run zx
  exact this

/-- The donor of a refill that is lost, if it has a load itself, stays marked from the birth on, and is lost within
267 dwells of the loss of its child, as long as its side is open. -/
theorem Urgent.wall_forsaken_w (on : k < j.s.Q) (off : onward j.s k dir)
    (G : e.Gift v T k (Support.walk dir k 1) dir u x)
    (dx : dawn j v ≤ u) (long : x+3*j.s.high ≤ z) (zt : z ≤ t) (tT : t ≤ T)
    (mate : ∀ y ∈ Set.Icc x t, member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) y)
    (kid : ∀ y ∈ Set.Ico x z, member j.A (Seventeen.baseAt j.A e.y k) y)
    (rear : ∀ y ∈ Set.Ico x z, j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) dir y)
    (link : ∀ y ∈ Set.Ico x z, j.contact (Seventeen.baseAt j.A e.y k) dir y)
    (some' : ∀ y ∈ Set.Ico x z, 0 < e.heft (Support.walk dir k 1) y)
    (more : ∀ y ∈ Set.Ico x z, e.heft (Support.walk dir k 1) y < e.heft k y)
    (gone : ∀ y ∈ Set.Icc z t, ¬(member j.A (Seventeen.baseAt j.A e.y k) y ∧
      j.contact (Seventeen.baseAt j.A e.y k) dir y)) :
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) t)).decaying = true ∧
      t < z+267*j.s.high := by
  have td := tT.trans Td
  have on' := walk_on_w on off
  have off' := onward_turn_w on off
  have back : near j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) (!dir) = Seventeen.baseAt j.A e.y k := by
    rw [beside_walk_w off',walk_turn_w off]
  have there := beside_walk_w (j:=j) (x:=e.y) off
  have turn (y : Time) : j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) (!dir) y ↔
      j.contact (Seventeen.baseAt j.A e.y k) dir y := by
    rw [←opposite_contact (j:=j) (x:=Seventeen.baseAt j.A e.y k) (dir:=dir),there]
  have xz : x ≤ z := le_self_add.trans long
  have xt : x ≤ t := xz.trans zt
  have dx' : dawn j v ≤ x := dx.trans G.first.le
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x t := ⟨j.ground,xt,mate,fun y h =>
    (q.early_tests on' (td.trans (dusk_room55 j v))).check (.inl rfl) ((stride (by norm_num) v).trans
      (dx'.trans h.1)) h.2⟩
  have meet : ∀ y ∈ Set.Ico x z, ∀ side, j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) side y := by
    intro y hy side
    by_cases eq : side = dir
    · rw [eq]; exact rear y hy
    rw [show side = !dir by cases side <;> cases dir <;> simp_all]
    exact (turn y).mpr (link y hy)
  have inner : ¬endCell (!dir) (j.markAt (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) t).toHead :=
    (q.wall_inner_w f clear seen Td clean on' ((eve_dawn_w j v).trans (dx'.trans xt)) tT (mate t ⟨xt,le_rfl⟩) (!dir)).mpr off'
  have more' : ∀ y ∈ Set.Ico x z, (j.fields.repair (j.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) y)).healing.val <
      (j.fields.repair (j.h (near j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) (!dir)) y)).healing.val := by
    intro y hy
    rw [back]
    exact more y hy
  have awake : ∀ y ∈ Set.Ico x (x+2*j.s.high), (j.fields.repair (j.h (near j.A
      (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) (!dir)) y)).dying.self = false := by
    intro y hy
    rw [back]
    have yz := hy.2.le.trans ((stride (by norm_num) x).trans long)
    exact G.calm y hy.1 hy.2 ((yz.trans zt).trans td) (fun w hw => kid w ⟨hw.1,hw.2.trans_lt
      (hy.2.trans_le ((stride (by norm_num) x).trans long))⟩)
  have cut : ∀ y ∈ Set.Icc z t, ¬j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) (!dir) y := by
    intro y hy l
    have := q.wall_peer_w f init big clear seen Td clean on' off' (dx'.trans (xz.trans hy.1)) (hy.2.trans tT)
      (mate y ⟨xz.trans hy.1,hy.2⟩) l
    rw [walk_turn_w off] at this
    exact gone y hy ⟨this,(turn y).mp l⟩
  have own : ∀ y ∈ Set.Ico x (x+2*j.s.high), 0 < (j.fields.repair (j.h
      (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) y)).healing.val :=
    fun y hy => some' y ⟨hy.1,hy.2.trans_le ((stride (by norm_num) x).trans long)⟩
  exact ⟨kept_mark f run long zt meet inner more' own awake cut,kept_falls f run long meet inner more' own awake cut⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
