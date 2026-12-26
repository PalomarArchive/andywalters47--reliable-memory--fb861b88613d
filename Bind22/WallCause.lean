module

public import Bind22.WallMain
public import Anchor22.DeepAnchor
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

/-! What a lost refill of a band at an end of the row saw: `Front.EndCauses` in both orientations. -/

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

theorem walk_step_w {x : ℤ} (room : dir = false → n < k) :
    near j.A (Seventeen.baseAt j.A x (Support.walk dir k n)) dir =
      Seventeen.baseAt j.A x (Support.walk dir k (n+1)) := by
  cases dir
  · exact Support.walk_near false (room rfl)
  simp only [Support.walk,ite_true]
  rw [forward_site,Nat.add_assoc]

/-- A linked row of 22 members beyond a pitch shows in its stored depth after 44 dwells. -/
theorem deep_roomy_w {dir : Bool} {x : ℤ} (room : dir = false → 21 < k) (st : s+44*j.s.high ≤ t)
    (runs : ∀ n ≤ 22, MemberRun j.A (Seventeen.baseAt j.A x (Support.walk dir k n)) s t)
    (links : ∀ n < 22, ∀ z ∈ Set.Icc s t,
      j.contact (Seventeen.baseAt j.A x (Support.walk dir k n)) dir z)
    (inner : ∀ n < 21, ∀ z ∈ Set.Icc s t,
      ¬endCell dir (j.A.F (j.A.h (Seventeen.baseAt j.A x (Support.walk dir k n)) z)).toHead) :
    delta < ((j.portal.repair (j.h (Seventeen.baseAt j.A x k) t)).depth dir).val := by
  have start : Support.walk dir k 0 = k := by cases dir <;> simp [Support.walk]
  have firm (n) (hn : n ≤ 20) (u) (hu : u ∈ Set.Icc s t) :
      member j.A (Seventeen.baseAt j.A x (Support.walk dir k (n+1))) u ∧
        guard j.A.M j.A.h (Seventeen.baseAt j.A x (Support.walk dir k (n+1))) u true ∧
        braced (neighborsAt j.A (Seventeen.baseAt j.A x (Support.walk dir k (n+1))) u) := by
    have test := (runs (n+1) (by omega)).tests u hu
    refine ⟨(runs (n+1) (by omega)).live u hu,test,braced_of_links j.ground test ?_⟩
    intro side
    by_cases way : side = dir
    · rw [way]
      refine .inl ⟨links (n+1) (by omega) u hu,?_⟩
      rw [walk_step_w (fun h => by have := room h; omega)]
      exact (runs (n+2) (by omega)).live u hu
    have way' : side = !dir := by cases side <;> cases dir <;> simp_all
    rw [way']
    have eq := walk_step_w (j:=j) (x:=x) (k:=k) (n:=n) (dir:=dir) (fun h => by have := room h; omega)
    have site : near j.A (Seventeen.baseAt j.A x (Support.walk dir k (n+1))) (!dir) =
        Seventeen.baseAt j.A x (Support.walk dir k n) := by
      have z := Gap15.back_site j.A (Seventeen.baseAt j.A x (Support.walk dir k n)) dir
      rw [eq] at z
      exact z
    refine .inl ⟨?_,by rw [site]; exact (runs n (by omega)).live u hu⟩
    have link := links n (by omega) u hu
    unfold contact at link
    rw [eq] at link
    unfold Gap15.neighborsAt
    rw [site]
    exact Thirteen.swap _ _ _ link
  have mid : s ≤ s+2*j.s.high := le_self_add
  have ready : s+2*j.s.high+42*j.s.high ≤ t := by
    refine le_trans (le_of_eq ?_) st
    ring
  have back : Backing j.portal j.h (Seventeen.baseAt j.A x k) dir (s+2*j.s.high) t := by
    refine ⟨fun n => Seventeen.baseAt j.A x (Support.walk dir k n),by simp only [start],?_⟩
    intro n short
    unfold delta at short
    have part := (runs n (by omega)).during mid (le_self_add.trans ready) le_rfl
    refine ⟨part.run,fun u l w => ?_⟩
    have hu : u ∈ Set.Icc s t := ⟨mid.trans l,w⟩
    obtain ⟨pair,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
      ((runs n (by omega)).tests u hu) (links n (by omega) u hu)
    rw [walk_step_w (fun h => by have := room h; omega)] at read
    have calm := awake_of_braced (actualLives j) j.ground
      (fun c lo' hi' => firm n (by omega) c ⟨lo',hi'.trans w⟩) l le_rfl
    exact ⟨lends_of_awake (A:=j.A) (fun _ => rfl) ⟨pair,inner n (by omega) u hu⟩ read calm,read⟩
  exact back.deep j.writesFace ready le_rfl

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T) (gd : dawn j v+j.s.high ≤ g)
include q f clear seen Td

/-- A link of the row: read off the band's links, or outside the band. -/
theorem Urgent.wall_tied_w (on : m+1 < j.s.Q) (lo : dawn j v ≤ z) (hi : z ≤ T)
    (H : r.L ≤ m+1 → m+1 ≤ r.R → e.WTie_w ((m:ℤ)+1) (z:ℝ)) : e.tied m z := by
  by_cases band : r.L ≤ m+1 ∧ m+1 ≤ r.R
  · exact (wtie_iff_w on).mp (H band.1 band.2)
  have zd := hi.trans Td
  have cv : c ≤ dawn j v := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (dawn_late j v))))
  have off : m+1 < r.L ∨ r.R ≤ m := by omega
  exact ⟨q.held_outer seen (by omega) (by omega) lo zd,q.held_outer seen on (by omega) lo zd,
    q.held_joint f clear on off ⟨cv.trans lo,(zd.trans (dusk_room55 j v)).trans q.room.le⟩
      (fun n o u y => seen n o u ⟨y.1,y.2.trans zd⟩)⟩

include clean gd in
/-- A member tied to 22 pitches on its right for 44 dwells has a deep row there. -/
theorem Urgent.wall_deep_right_w (far : k+22 < j.s.Q) (st : a+44*j.s.high ≤ t) (ga : g ≤ a) (tT : t ≤ T)
    (ties : ∀ z ∈ Set.Icc a t, ∀ m, k ≤ m → m < k+22 → e.tied m z) :
    delta < ((j.portal.repair (j.h (Seventeen.baseAt j.A e.y k) t)).depth true).val := by
  have low : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
  have at' : a ≤ t := le_self_add.trans st
  have guard' {m : ℕ} (on : m < j.s.Q) {z : Time} (hz : z ∈ Set.Icc a t) :
      guard j.M j.h (Seventeen.baseAt j.A e.y m) z true :=
    (q.early_tests on (((hz.2.trans tT).trans Td).trans (dusk_room55 j v))).check (.inl rfl)
      (low.trans (ga.trans hz.1)) le_rfl
  refine deep_roomy_w (dir:=true) (s:=a) (fun h => Bool.noConfusion h) st (fun n hn => ?_) (fun n hn z hz => ?_)
    (fun n hn z hz => ?_)
  · simp only [Support.walk,ite_true]
    refine ⟨j.ground,at',fun z hz => ?_,fun z hz => guard' (by omega) hz⟩
    rcases Nat.lt_or_ge n 22 with lt|ge
    · exact (ties z hz (k+n) (by omega) (by omega)).1
    have g := (ties z hz (k+21) (by omega) (by omega)).2.1
    rw [show n = 22 by omega]
    exact g
  · simp only [Support.walk,ite_true]
    exact joint_contact.mp (ties z hz (k+n) (by omega) (by omega)).2.2
  simp only [Support.walk,ite_true]
  exact (q.wall_inner_w f clear seen Td clean (m:=k+n) (by omega)
    ((eve_dawn_w j v).trans (le_self_add.trans (gd.trans (ga.trans hz.1)))) (hz.2.trans tT)
    (ties z hz (k+n) (by omega) (by omega)).1 true).mpr (show k+n+1 < j.s.Q by omega)

include clean gd in
/-- A member tied to 22 pitches on its left for 44 dwells has a deep row there. -/
theorem Urgent.wall_deep_left_w (on : k < j.s.Q) (far : 22 ≤ k) (st : a+44*j.s.high ≤ t) (ga : g ≤ a) (tT : t ≤ T)
    (ties : ∀ z ∈ Set.Icc a t, ∀ m, m < k → k ≤ m+22 → e.tied m z) :
    delta < ((j.portal.repair (j.h (Seventeen.baseAt j.A e.y k) t)).depth false).val := by
  have low : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
  have at' : a ≤ t := le_self_add.trans st
  have guard' {m : ℕ} (on : m < j.s.Q) {z : Time} (hz : z ∈ Set.Icc a t) :
      guard j.M j.h (Seventeen.baseAt j.A e.y m) z true :=
    (q.early_tests on (((hz.2.trans tT).trans Td).trans (dusk_room55 j v))).check (.inl rfl)
      (low.trans (ga.trans hz.1)) le_rfl
  refine deep_roomy_w (dir:=false) (s:=a) (fun _ => by omega) st (fun n hn => ?_) (fun n hn z hz => ?_)
    (fun n hn z hz => ?_)
  · simp only [Support.walk,Bool.false_eq_true,ite_false]
    refine ⟨j.ground,at',fun z hz => ?_,fun z hz => guard' (by omega) hz⟩
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · have g := (ties z hz (k-1) (by omega) (by omega)).2.1
      rwa [Nat.sub_add_cancel (by omega)] at g
    exact (ties z hz (k-n) (by omega) (by omega)).1
  · simp only [Support.walk,Bool.false_eq_true,ite_false]
    obtain ⟨m,hm⟩ : ∃ m, k-n = m+1 := ⟨k-n-1,by omega⟩
    have g := ties z hz m (by omega) (by omega)
    rw [hm]
    exact joint_back.mp g.2.2
  simp only [Support.walk,Bool.false_eq_true,ite_false]
  obtain ⟨m,hm⟩ : ∃ m, k-n = m+1 := ⟨k-n-1,by omega⟩
  have g := ties z hz m (by omega) (by omega)
  rw [hm]
  exact (q.wall_inner_w f clear seen Td clean (m:=m+1) (by omega)
    ((eve_dawn_w j v).trans (le_self_add.trans (gd.trans (ga.trans hz.1)))) (hz.2.trans tT) g.2.1 false).mpr
    (show 0 < m+1 by omega)
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include q f init big clear seen Td clean calm gd old lends gs

/-- A refill is lost open towards the lip with at most 21 pitches between it and the end of the row, or at the full
load, or saw a neighbour of higher load at a covered call shortly before. -/
theorem Urgent.wall_saw_w (roomL : r.L = 0 ∨ 22 ≤ r.L) (roomR : r.R = j.s.Q ∨ r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (h : e.CentreLoss r v T k t w) (so : s ≤ o) (ow : o < w) (wE : w ≤ E)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o) :
    (¬e.WTie_w (k:ℤ) (t:ℝ) ∧ j.s.Q ≤ k+22 ∧ r.R = j.s.Q) ∨ (¬e.WTie_w ((k:ℤ)+1) (t:ℝ) ∧ k ≤ 21 ∧ r.L = 0) ∨
    e.heft k t = 43 ∨ ∃ x, o < x ∧ x ≤ t ∧ t ≤ x+531*j.s.high ∧
      (∀ z ∈ Set.Icc x t, member j.A (Seventeen.baseAt j.A e.y k) z) ∧
      (∀ side, onward j.s k side → member j.A (Seventeen.baseAt j.A e.y (Support.walk side k 1)) x ∧
        j.contact (Seventeen.baseAt j.A e.y k) side x) ∧
      ∃ side, onward j.s k side ∧ e.heft k t < e.heft (Support.walk side k 1) x := by
  have ins := r.inside
  have kl := h.lo
  have kr := h.hi
  have on : k < j.s.Q := by omega
  have tw := h.act.before
  have tT := tw.le.trans h.stop
  have td := tT.trans Td
  have go : g+133*j.s.high ≤ o := gs.trans so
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
  have calm' := calm kl kr h.stop R
  have start : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x :=
    ⟨born.before,born.short,born.started,born.born,le_rfl,fun y hy => born.held y ⟨hy.1,hy.2.trans xt⟩⟩
  have gx := go.trans ox.le
  have room := q.born_room_w f init big clear seen Td clean gd lends on gx (xt.trans tT) start
  have G := q.wall_gift_w f init big clear seen Td clean calm gd old on (roomy_onward_w room).1 gx (xt.trans tT) start
  have flat (y) (xy : x ≤ y) (yt : y ≤ t) : e.heft k y = e.heft k t := by
    have h₁ := G.rises y xy (yt.trans td) (fun z hz => run.live z ⟨hz.1,hz.2.trans yt⟩)
    have h₂ := G.rises t xt td (fun z hz => run.live z hz)
    exact h₁.trans h₂.symm
  by_cases top : e.heft k t = 43
  · exact .inr (.inr (.inl top))
  have low : ∀ y ∈ Set.Icc x t, (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) y)).healing.val < healSpan := by
    intro y hy
    have h₁ := flat y hy.1 hy.2
    have := heft_cap (e:=e) (k:=k) (z:=t)
    change e.heft k y < 43
    omega
  have ready := q.wall_loss_ready_w f clear seen Td clean h
  have long : x+260*j.s.high < t := last_margin run full.ge ready.1
  have short := dusk_near dx.le td
  have here : t ∈ Set.Icc x t := ⟨xt,le_rfl⟩
  have m : (j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.kind = .member := h.live
  have guard' := q.loss_test55 Td h ((stride (by norm_num) v).trans h.start) le_rfl
  have et : eve_w j v ≤ t := (eve_dawn_w j v).trans h.start
  rcases departure (j.physical (atTime j.h t) _ _ h.act.called) m h.gone with fin|⟨_,_,why⟩
  · have last : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).age.val = j.s.U-1 := fin.1.1
    have same : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val =
        (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).age.val :=
      congrArg (fun c => c.age.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))
    have doom : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).doomed = true :=
      (congrArg (fun c => c.doomed) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))).trans fin.2
    have site : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).addr.val = center j.s ∨
        Control.expelled (j.readControl (Seventeen.baseAt j.A e.y k) t) :=
      (fin.1.2.2.2.2.2.2 m fin.2).imp_left (congrArg (fun c => c.addr.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))).trans
    exact (h.calm ⟨doom,same.trans last,site⟩).elim
  rcases why with ⟨side,blocked,notcov,thin|kind|final⟩|⟨hot,side,_,apart,bare⟩
  · have off : onward j.s k side :=
      (q.wall_inner_w f clear seen Td clean on et tT h.live side).mp (fun x => Control.purge_member _ m notcov (.inl ⟨m,x⟩))
    have open' : ¬e.WTie_w (tieOf side k) (t:ℝ) := fun tie => by
      obtain ⟨peer,meet⟩ := ((wtie_of_w on).mp tie).2 off
      exact blocked (backed_side guard' meet (by rw [beside_walk_w off]; exact peer))
    obtain ⟨y,hy⟩ := exists_add_of_le ((stride (show (44:Time) ≤ 260 by norm_num) x).trans long.le)
    have eq : x+y+44*j.s.high = t := by rw [hy]; ring
    have xy : x ≤ x+y := le_self_add
    have yt : x+y ≤ t := eq ▸ le_self_add
    have gy : g ≤ x+y := (le_self_add.trans gx).trans xy
    have T44 := ties (n:=k) (y:=((x+y:Time):ℝ)) (z:=(t:ℝ)) (by exact_mod_cast kl) (by exact_mod_cast kr)
      (by exact_mod_cast (so.trans ox.le).trans xy) (by exact_mod_cast yt) (by exact_mod_cast tw.le.trans wE)
      (fun u p₁ p₂ => by
        obtain ⟨u,rfl⟩ := real_date p₁
        exact (wmem_iff_w on).mpr (run.live u ⟨xy.trans (by exact_mod_cast p₁),by exact_mod_cast p₂⟩))
    have dz {z : Time} (hz : z ∈ Set.Icc (x+y) t) : dawn j v ≤ z := dx.le.trans (xy.trans hz.1)
    cases side
    · rcases T44 with G'|G'
      swap
      · exact (open' (by simpa [tieOf] using G' t (by exact_mod_cast yt) le_rfl k (by exact_mod_cast kl) le_rfl)).elim
      by_cases far : k+22 < j.s.Q
      · exact (thin.not_gt (q.wall_deep_right_w f clear seen Td clean gd far eq.le gy tT (fun z hz m' km mk =>
          q.wall_tied_w f clear seen Td (by omega) (dz hz) (hz.2.trans tT) (fun _ mR =>
            G' z (by exact_mod_cast hz.1) (by exact_mod_cast hz.2) ((m':ℤ)+1) (by omega) (by omega))))).elim
      exact .inl ⟨by simpa [tieOf] using open',by omega,by omega⟩
    rcases T44 with G'|G'
    · exact (open' (by simpa [tieOf] using G' t (by exact_mod_cast yt) le_rfl ((k:ℤ)+1) (by omega) (by omega))).elim
    by_cases far : 22 ≤ k
    · exact (thin.not_gt (q.wall_deep_left_w f clear seen Td clean gd on far eq.le gy tT (fun z hz m' km mk =>
        q.wall_tied_w f clear seen Td (by omega) (dz hz) (hz.2.trans tT) (fun Lm _ =>
          G' z (by exact_mod_cast hz.1) (by exact_mod_cast hz.2) ((m':ℤ)+1) (by omega) (by omega))))).elim
    exact .inr (.inl ⟨by simpa [tieOf] using open',by omega,by omega⟩)
  · exact (kind m).elim
  · exact (calm' t here final).elim
  obtain ⟨y,z,hit,xy,zt,near₀,shut,⟨side,ne,more⟩⟩ := last_mark run short (born_timer f born) low calm'
    (born_cold f born) hot (by rw [ready.1]; exact Nat.one_pos) born.started
  have yt := hit.before.le.trans zt
  have live := run.live y ⟨xy,yt⟩
  have yT := yt.trans tT
  have ey : eve_w j v ≤ y := (eve_dawn_w j v).trans (dx.le.trans xy)
  have meet (sd : Bool) (off : onward j.s k sd) : j.contact (Seventeen.baseAt j.A e.y k) sd y := by
    by_contra no
    exact shut ⟨sd,(member_exposed _ _ (show (j.A.F (j.A.h _ y)).kind = .member from live)).mpr
      ⟨fun l => no (read_link l),(q.wall_inner_w f clear seen Td clean on ey yT live sd).mpr off⟩⟩
  have off : onward j.s k side :=
    (q.wall_inner_w f clear seen Td clean on ey yT live side).mp (fun x => ne ⟨(actor_kind _).trans live,x⟩)
  refine .inr (.inr (.inr ⟨y,ox.trans_le xy,yt,near₀,fun z hz => run.live z ⟨xy.trans hz.1,hz.2⟩,
    fun sd off' => ⟨q.wall_peer_w f init big clear seen Td clean on off' (dx.le.trans xy) yT live (meet sd off'),
      meet sd off'⟩,side,off,?_⟩))
  rw [(link_port (run.tests y ⟨xy,yt⟩) (meet side off)).2,beside_walk_w off] at more
  rw [←flat y xy yt]
  exact more

/-- `Front.EndCauses` for a band that reaches the right end of the row. -/
theorem Urgent.wall_causes_right_w (hR : r.R = j.s.Q) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    Front.EndCauses (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w (e.CentreLost r v T g) e.Heft := by
  rintro n o t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩ so ow wE gone
  have kl := h.lo
  have on : k < j.s.Q := h.hi.trans_le r.inside
  obtain ⟨o,rfl⟩ := real_date so
  rcases q.wall_saw_w f init big clear seen Td clean calm gd old lends gs (.inr roomL) (.inl hR) ties h
    (by exact_mod_cast so) (by exact_mod_cast ow) (by exact_mod_cast wE) (fun m => gone ((wmem_iff_w on).mpr m)) with
    a|a|a|⟨x,ox,xt,near₀,all,meet,side,off,more⟩
  · exact .inl ⟨a.1,by have := a.2.1; omega⟩
  · have := a.2.1
    omega
  · exact .inr (.inl (by rw [heft_eq]; exact a))
  refine .inr (.inr ⟨x,by exact_mod_cast ox,by exact_mod_cast xt,by exact_mod_cast near₀,fun u xu ut => ?_,
    (wtie_left_w on).mpr ⟨all x ⟨le_rfl,xt⟩,meet false⟩,(wtie_right_w on).mpr ⟨all x ⟨le_rfl,xt⟩,meet true⟩,?_⟩)
  · obtain ⟨u,rfl⟩ := real_date xu
    exact (wmem_iff_w on).mpr (all u ⟨by exact_mod_cast xu,by exact_mod_cast ut⟩)
  rw [heft_eq]
  cases side
  · left
    simp only [onward,Support.walk,Bool.false_eq_true,ite_false] at off more
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega,heft_eq]
    exact more
  right
  simp only [Support.walk,ite_true] at more
  rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega,heft_eq]
  exact more

/-- `Front.EndCauses` for a band that reaches the left end of the row, mirrored. -/
theorem Urgent.wall_causes_left_w (hL : r.L = 0) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    Front.EndCauses (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.WTie_w (1-m))
      (fun y => e.CentreLost r v T g (-y)) (fun m => e.Heft (-m)) := by
  intro n o t w d so ow wE gone
  obtain ⟨k,t,w,hk,rfl,rfl,h,gw⟩ := d
  obtain rfl : n = -(k:ℤ) := by omega
  have kr := h.hi
  have on : k < j.s.Q := h.hi.trans_le r.inside
  obtain ⟨o,rfl⟩ := real_date so
  have e1 : (1:ℤ)-(-(k:ℤ)) = (k:ℤ)+1 := by ring
  have e2 : 1-(-(k:ℤ)+1) = (k:ℤ) := by ring
  have e3 : -(-(k:ℤ)-1) = (k:ℤ)+1 := by ring
  have e4 : -(-(k:ℤ)+1) = (k:ℤ)-1 := by ring
  show (¬e.WTie_w (1 - -(k:ℤ)) t ∧ 1-(r.L:ℤ) ≤ -(k:ℤ)+22) ∨ e.Heft (- -(k:ℤ)) t = 43 ∨ ∃ i, (o:ℝ) < i ∧ i ≤ t ∧
    (t:ℝ) ≤ i+531*j.s.high ∧ (∀ u, i ≤ u → u ≤ t → e.WMem_w (- -(k:ℤ)) u) ∧ e.WTie_w (1 - -(k:ℤ)) i ∧
    e.WTie_w (1-(-(k:ℤ)+1)) i ∧ (e.Heft (- -(k:ℤ)) t < e.Heft (-(-(k:ℤ)-1)) i ∨
      e.Heft (- -(k:ℤ)) t < e.Heft (-(-(k:ℤ)+1)) i)
  rw [neg_neg,e1,e2,e3,e4]
  rcases q.wall_saw_w f init big clear seen Td clean calm gd old lends gs (.inl hL) (.inr roomR) ties h
    (by exact_mod_cast so) (by exact_mod_cast ow) (by exact_mod_cast wE)
    (fun m => gone (show e.WMem_w (- -(k:ℤ)) _ by rw [neg_neg]; exact (wmem_iff_w on).mpr m)) with
    a|a|a|⟨x,ox,xt,near₀,all,meet,side,off,more⟩
  · have := a.2.1
    omega
  · exact .inl ⟨a.1,by have := a.2.1; omega⟩
  · exact .inr (.inl (by rw [heft_eq]; exact a))
  refine .inr (.inr ⟨x,by exact_mod_cast ox,by exact_mod_cast xt,by exact_mod_cast near₀,fun u xu ut => ?_,
    (wtie_right_w on).mpr ⟨all x ⟨le_rfl,xt⟩,meet true⟩,(wtie_left_w on).mpr ⟨all x ⟨le_rfl,xt⟩,meet false⟩,?_⟩)
  · obtain ⟨u,rfl⟩ := real_date xu
    exact (wmem_iff_w on).mpr (all u ⟨by exact_mod_cast xu,by exact_mod_cast ut⟩)
  rw [heft_eq]
  cases side
  · right
    simp only [onward,Support.walk,Bool.false_eq_true,ite_false] at off more
    rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega,heft_eq]
    exact more
  left
  simp only [Support.walk,ite_true] at more
  rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by omega,heft_eq]
  exact more

include ET in
/-- The charge for the losses of a band that reaches the right end of the row. -/
theorem Urgent.wall_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    ∃ Z : ℝ, ∀ {n t w}, e.CentreLost r v T g n t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) ∨
      (∃ m t' w', e.CentreLost r v T g m t' w' ∧ Front.Paid (s:ℝ) e.WMem_w e.Heft m w' ∧ w' ≤ w+11300*j.s.high ∧
        w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) :=
  q.wall_toll_right f init big clear seen Td clean calm gd old lends gs ET hR LR size ties
    (q.wall_causes_right_w f init big clear seen Td clean calm gd old lends gs hR roomL ties)

include ET in
/-- The charge for the losses of a band that reaches the left end of the row, in mirrored coordinates. -/
theorem Urgent.wall_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    ∃ Z : ℝ, ∀ {n t w}, e.CentreLost r v T g (-n) t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) ∨
      (∃ m t' w', e.CentreLost r v T g (-m) t' w' ∧ Front.Paid (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.Heft (-m)) m w' ∧
        w' ≤ w+11300*j.s.high ∧ w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) :=
  q.wall_toll_left f init big clear seen Td clean calm gd old lends gs ET hL LR size ties
    (q.wall_causes_left_w f init big clear seen Td clean calm gd old lends gs hL roomR ties)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
