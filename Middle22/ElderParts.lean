module

public import Middle22.GiftBand
public import Middle22.Refill
public import Mine.TracesPair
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

/-! What a lost refill saw, and what becomes of the donor of a lost refill, in the physical band. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

/-- The load of pitch k at z. -/
def heft (e : j.RecoveryWindow) (k : ℕ) (z : Time) : ℕ :=
  (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).healing.val

theorem heft_cap : e.heft k z ≤ 43 := by
  have := (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).healing.isLt
  have eq : healSpan = 43 := rfl
  unfold heft
  omega

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk55 j v))
include q lane seen

omit seen lane in
theorem Urgent.land_early : c ≤ dawn j v :=
  le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans (dawn_late j v))))

include f in
/-- A member of the row, away from its ends, is not at an end address. -/
theorem Urgent.row_inner (m₀ : 0 < m) (on : m+1 < j.s.Q) (lo : dawn j v ≤ z) (hi : z ≤ dusk55 j v)
    (live : member j.A (Seventeen.baseAt j.A e.y m) z) (dir : Bool) :
    ¬endCell dir (j.markAt (Seventeen.baseAt j.A e.y m) z).toHead := by
  have plant : e.planted r c z := fun n o u y => seen n o u ⟨y.1,y.2.trans hi⟩
  by_cases band : r.L ≤ m ∧ m < r.R
  · exact q.bay_placed_inner f lane band.1 band.2 ((stride (by norm_num) v).trans lo) (hi.trans (dusk_room55 j v)) plant
      live dir
  have main := q.standing lane.cover (k:=m) ⟨by omega,by omega⟩
    ⟨q.land_early.trans lo,(hi.trans (dusk_room55 j v)).trans q.room.le⟩ plant
  change ¬index (j.markAt (Nineteen.place j.s e.y m) z).toHead = _
  rw [index,q.still_at f (by omega) main,Int.emod_eq_of_lt (by omega) (by change (m:ℤ) < j.s.Q; omega)]
  cases dir
  · change ¬(m:ℤ) = 0
    omega
  change ¬(m:ℤ) = (j.s.Q:ℤ)-1
  omega

include f init big in
/-- Whatever a member of the row is linked to is a member. -/
theorem Urgent.row_peer (m₀ : 0 < m) (on : m+1 < j.s.Q) (lo : dawn j v ≤ z) (hi : z ≤ dusk55 j v)
    (live : member j.A (Seventeen.baseAt j.A e.y m) z) {side : Bool}
    (meet : j.contact (Seventeen.baseAt j.A e.y m) side z) :
    member j.A (Seventeen.baseAt j.A e.y (Support.walk side m 1)) z := by
  have on' : Support.walk side m 1 < j.s.Q := by
    cases side <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have eq := step_beside (j:=j) (x:=e.y) (dir:=side) m₀
  have ow := hi.trans (dusk_room55 j v)
  have lo' : v+51190*j.s.high ≤ z := (dawn_late j v).trans lo
  have here := q.row_inner f lane seen m₀ on lo hi live side
  by_contra no
  unfold contact at meet
  rw [eq] at meet
  have lx := (q.row_tests (by omega) ow).legal j.ground (j.protocol f).table (.inl rfl) lo' le_rfl meet.1
  have ly := (q.row_tests on' ow).legal j.ground (j.protocol f).table (.inl rfl) lo' le_rfl meet.2.1
  have step : place (j.occupant (Seventeen.baseAt j.A e.y (Support.walk side m 1)) z) =
      place (j.occupant (Seventeen.baseAt j.A e.y m) z)+sign side := by
    rcases meet.2.2.1 with g|g
    · exact (Twelve.boundary side _ _ g.2.1).mpr here
    exact g.address
  have old := (mixed_ages lx ly meet step live no).2
  have young := q.after_clearance f init big on' ⟨lo',ow⟩ no meet.2.1
  exact ((Nat.le_add_right _ _).trans_lt young).ne old

variable (lends : j.Lends) (Td : T ≤ dusk55 j v) (gd : dawn j v+j.s.high ≤ g) (loyal : e.centreUnretired r v g T)

include f init big lends Td gd loyal in
/-- A refill is lost at the full load, or saw a neighbour of higher load at a covered call shortly before. -/
theorem Urgent.saw (h : e.CentreLoss r v T k t w) (go : g+133*j.s.high ≤ o) (ow : o < w) (wT : w+40*j.s.high ≤ T)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o) :
    e.heft k t = 43 ∨ ∃ x, o < x ∧ x ≤ t ∧ t ≤ x+531*j.s.high ∧
      (∀ z ∈ Set.Icc x t, member j.A (Seventeen.baseAt j.A e.y k) z) ∧
      (∀ side, j.contact (Seventeen.baseAt j.A e.y k) side x) ∧
      ∃ side, e.heft k t < e.heft (Support.walk side k 1) x := by
  have ll := lane.l
  have hh := lane.h
  have kl := h.lo
  have kr := h.hi
  have on : k < j.s.Q := by omega
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have tw := h.act.before
  have wd := h.stop.trans Td
  have td := tw.le.trans wd
  have dO : dawn j v ≤ o := le_self_add.trans (gd.trans (le_self_add.trans go))
  have ot : o < t := by
    by_contra! late
    refine gone ?_
    unfold member
    rw [h.act.held o late ow]
    exact h.live
  obtain ⟨dir,u,x,ox,xt,born,run,fresh,full⟩ := reborn f (q.early_tests on (td.trans (dusk_room55 j v)))
    (q.old_young55 f init big on td) h.live ((stride (by norm_num) v).trans dO) ot.le gone
  have dx := dO.trans_lt ox
  have R : e.Refill v k x t w := ⟨dx,run,fresh,⟨dir,u,born⟩,born_cold f born,born_timer f born,h.act,h.gone⟩
  have calm := q.calm_holds f init big lane kl kr (wd.trans (dusk_room55 j v))
    (fun n o z y => seen n o z ⟨y.1,y.2.trans wd⟩) R
  have start : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x :=
    ⟨born.before,born.short,born.started,born.born,le_rfl,fun y hy => born.held y ⟨hy.1,hy.2.trans xt⟩⟩
  have on' : Support.walk dir k 1 < j.s.Q := by
    cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have G := q.gift f init big lane seen Td gd (fun k t w a b c d => loyal k t w a b c d) on on'
    (step_beside (by omega)) (go.trans ox.le) (xt.trans (tw.le.trans h.stop)) start
  have flat (y) (xy : x ≤ y) (yt : y ≤ t) : e.heft k y = e.heft k t := by
    have h₁ := G.rises y xy (yt.trans td) (fun z hz => run.live z ⟨hz.1,hz.2.trans yt⟩)
    have h₂ := G.rises t xt td (fun z hz => run.live z hz)
    exact h₁.trans h₂.symm
  by_cases top : e.heft k t = 43
  · exact .inl top
  have low : ∀ y ∈ Set.Icc x t, (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) y)).healing.val < healSpan := by
    intro y hy
    have h₁ := flat y hy.1 hy.2
    have := heft_cap (e:=e) (k:=k) (z:=t)
    change e.heft k y < 43
    omega
  have long : x+260*j.s.high < t := last_margin run full.ge (q.loss_ready55 lane Td h).1
  have short := dusk_near dx.le td
  have tT : t+40*j.s.high ≤ T := (add_le_add_left tw.le _).trans wT
  obtain ⟨y,hy⟩ := exists_add_of_le ((stride (show (44:Time) ≤ 260 by norm_num) x).trans long.le)
  have eq : x+y+44*j.s.high = t := by rw [hy]; ring
  have xy : x ≤ x+y := le_self_add
  have yt : x+y ≤ t := eq ▸ le_self_add
  have ties := q.newborn_tied f init big lane seen lends Td gd loyal (k:=k) (o:=o) (s:=x+y) (E:=t) kl kr go
    (ox.le.trans xy) yt tT gone (fun z hz => run.live z ⟨xy.trans hz.1,hz.2⟩)
  have from44 {z} (hz : t ≤ z+44*j.s.high) : x+y ≤ z := by
    rw [←eq] at hz
    exact le_of_add_le_add_right hz
  have deep := q.end_deep55 f lane seen Td gd h
    (ties.imp (fun G z a b => G z ⟨from44 a,b⟩) (fun G z a b => G z ⟨from44 a,b⟩))
    ((stride (by norm_num) g).trans ((le_of_eq (by ring : g+393*j.s.high = g+133*j.s.high+260*j.s.high)).trans
      ((add_le_add_left (go.trans ox.le) _).trans long.le)))
  rcases R.cause55 f short calm with ⟨side,bare,thin⟩|⟨-,⟨hot,-⟩,-⟩
  · exact absurd (deep side bare) thin.not_gt
  obtain ⟨y,z,hit,xy,zt,near₀,shut,⟨side,-,more⟩⟩ := last_mark run short (born_timer f born) low calm
    (born_cold f born) hot (by rw [(q.loss_ready55 lane Td h).1]; exact Nat.one_pos) born.started
  have yt := hit.before.le.trans zt
  have live := run.live y ⟨xy,yt⟩
  have yd := yt.trans td
  have dy := dx.le.trans xy
  have meet (side : Bool) : j.contact (Seventeen.baseAt j.A e.y k) side y := by
    by_contra no
    exact shut ⟨side,(member_exposed _ _ (show (j.A.F (j.A.h _ y)).kind = .member from live)).mpr
      ⟨fun l => no (read_link l),q.row_inner f lane seen (by omega) (by omega) dy yd live side⟩⟩
  refine .inr ⟨y,ox.trans_le xy,yt,near₀,fun z hz => run.live z ⟨xy.trans hz.1,hz.2⟩,meet,side,?_⟩
  rw [(link_port (run.tests y ⟨xy,yt⟩) (meet side)).2,step_beside (by omega)] at more
  rw [←flat y xy yt]
  exact more

include f in
/-- The link beyond the donor, away from the child: outside the band it is always there. -/
theorem Urgent.rear_link (kl : r.L ≤ k) (kr : k < r.R) (lo : dawn j v ≤ z) (hi : z ≤ dusk55 j v)
    (off : Support.walk dir k 1 < r.L ∨ r.R ≤ Support.walk dir k 1) :
    j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) dir z := by
  have ll := lane.l
  have hh := lane.h
  have link {n : ℕ} (on : n+1 < j.s.Q) (off : n+1 < r.L ∨ r.R ≤ n) : joint j.A e.y z n :=
    q.ridge_joint f lane.cover on off ⟨q.land_early.trans lo,(hi.trans (dusk_room55 j v)).trans q.room.le⟩
      (fun n o u y => seen n o u ⟨y.1,y.2.trans hi⟩)
  cases dir
  · simp only [Support.walk,Bool.false_eq_true,ite_false] at off ⊢
    obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    exact joint_back.mp (link (n:=n) (by omega) (by omega))
  simp only [Support.walk,ite_true] at off ⊢
  exact joint_contact.mp (link (n:=k+1) (by omega) (by omega))

omit q lane seen in
theorem walk_back (pos : 0 < k) : Support.walk (!dir) (Support.walk dir k 1) 1 = k := by
  cases dir <;> simp only [Support.walk,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega

include f init big in
/-- The donor of a refill that is lost, if it has a load itself, stays marked from the birth on, and is lost within 267 dwells of the loss
of its child, as long as its side is open. -/
theorem Urgent.forsaken (kl : r.L ≤ k) (kr : k < r.R) (G : e.Gift v T k (Support.walk dir k 1) dir u x)
    (dx : dawn j v ≤ u) (long : x+3*j.s.high ≤ z) (zt : z ≤ t) (td : t ≤ dusk55 j v)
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
  have ll := lane.l
  have hh := lane.h
  have m₀ : 0 < Support.walk dir k 1 := by
    cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have on : Support.walk dir k 1+1 < j.s.Q := by
    cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have back : near j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) (!dir) = Seventeen.baseAt j.A e.y k := by
    rw [step_beside m₀,walk_back (by omega)]
  have there := step_beside (j:=j) (x:=e.y) (k:=k) (dir:=dir) (by omega)
  have turn (y : Time) : j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) (!dir) y ↔
      j.contact (Seventeen.baseAt j.A e.y k) dir y := by
    rw [←opposite_contact (j:=j) (x:=Seventeen.baseAt j.A e.y k) (dir:=dir),there]
  have xz : x ≤ z := le_self_add.trans long
  have xt : x ≤ t := xz.trans zt
  have dx' : dawn j v ≤ x := dx.trans G.first.le
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x t := ⟨j.ground,xt,mate,fun y h =>
    (q.early_tests (by omega) (td.trans (dusk_room55 j v))).check (.inl rfl) ((stride (by norm_num) v).trans
      (dx'.trans h.1)) h.2⟩
  have meet : ∀ y ∈ Set.Ico x z, ∀ side, j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) side y := by
    intro y hy side
    by_cases eq : side = dir
    · rw [eq]; exact rear y hy
    rw [show side = !dir by cases side <;> cases dir <;> simp_all]
    exact (turn y).mpr (link y hy)
  have inner := q.row_inner f lane seen m₀ on (dx'.trans xt) td (mate t ⟨xt,le_rfl⟩) (!dir)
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
    have := q.row_peer f init big lane seen m₀ on (dx'.trans (xz.trans hy.1)) (hy.2.trans td)
      (mate y ⟨xz.trans hy.1,hy.2⟩) l
    rw [walk_back (by omega)] at this
    exact gone y hy ⟨this,(turn y).mp l⟩
  have own : ∀ y ∈ Set.Ico x (x+2*j.s.high), 0 < (j.fields.repair (j.h
      (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) y)).healing.val :=
    fun y hy => some' y ⟨hy.1,hy.2.trans_le ((stride (by norm_num) x).trans long)⟩
  exact ⟨kept_mark f run long zt meet inner more' own awake cut,kept_falls f run long meet inner more' own awake cut⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.forsaken
