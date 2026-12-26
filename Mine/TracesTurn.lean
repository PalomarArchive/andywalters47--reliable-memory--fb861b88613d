module

public import Mine.TracesCall
public import Mine.LinkQuick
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

/-! The fact `turn` of `LocalFacts`, from three of the others. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o t u v w z α β : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- A pitch that lost its member has none again for 88 dwells. -/
theorem Urgent.return_wait (q : e.Urgent i v a b) (on : k < j.s.Q) (start : dawn j v ≤ α)
    (last : β ≤ v+60000000*j.s.high) (first : member j.A (Seventeen.baseAt j.A e.y k) α)
    (ag : α ≤ g) (gb : g ≤ β) (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) g)
    (back : member j.A (Seventeen.baseAt j.A e.y k) β) : α+88*j.s.high ≤ β := by
  by_contra! quick
  have test := q.row_tests on last
  refine gone (still_member (j:=j) (x:=Seventeen.baseAt j.A e.y k) (E:=v+51190*j.s.high) (α:=α) (β:=β)
    ?_ ?_ (fun w h => test.check (.inl rfl) h.1 h.2) (fun s w h => test.check (.inr ⟨s,rfl⟩) h.1 h.2)
    first (ag.trans gb) quick back g ⟨ag,gb⟩)
  · refine le_trans ?_ le_add_self
    exact le_mul_of_one_le_left zero_le (by norm_num)
  refine le_trans (le_of_eq ?_) ((add_le_add_right (mul_le_mul_of_nonneg_right
    (show (51191:Time) ≤ 51200 by norm_num) zero_le) v).trans start)
  change v+51190*j.s.high+j.s.high = _
  ring

/-- The fatal read of a refill finds the death announced and its wait at one. -/
theorem Refill.fatal (h : e.Refill v k a t w) (calm : h.unforged) :
    (j.cell (j.A.h (Seventeen.baseAt j.A e.y k) t)).2.death.dying = true ∧
      j.dieLeft (Seventeen.baseAt j.A e.y k) t ≤ 1 ∧
      ((∃ side, ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side ∧
        ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta) ∨
        (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).decaying = true) := by
  let x := Seventeen.baseAt j.A e.y k
  have dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val) := calm
  have here : t ∈ Set.Icc a t := ⟨h.run.first,le_rfl⟩
  have m : (j.A.F (j.A.h x t)).kind = .member := h.run.live t here
  have size : 0 < j.s.Q := by have := (stages j.s).1; omega
  rcases departure (j.physical (atTime j.h t) x _ h.act.called) m h.gone with fin|⟨dies,one,why⟩
  · have last : (j.A.F (j.A.h x t)).age.val = j.s.U-1 := fin.1.1
    have same : (j.fields.repair (j.h x t)).age.val = (j.A.F (j.A.h x t)).age.val :=
      congrArg (fun c => c.age.val) (j.fields.actor (j.h x t))
    have doom : (j.fields.repair (j.h x t)).doomed = true :=
      (congrArg (fun c => c.doomed) (j.fields.actor (j.h x t))).trans fin.2
    have st := stages j.s
    have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
    exact (dry t here ⟨doom,by omega⟩).elim
  refine ⟨dies,?_,?_⟩
  · have dies' : (j.cell (j.A.h x t)).2.death.dying = true := dies
    have one' : (j.cell (j.A.h x t)).2.death.wait.val = 1 := one
    change Fourteen.left (j.cell (j.A.h x t)).2.death ≤ 1
    simp [Fourteen.left,dies',one']
  rcases why with ⟨side,blocked,_,thin|kind|final⟩|⟨hot,_⟩
  · exact .inl ⟨side,blocked,thin⟩
  · exact (kind m).elim
  · exact (dry t here final).elim
  exact .inr hot

/-- The refill's own birth: until then the pitch held a latent letter from the grant's read on. -/
theorem latent_before {x : ℤ} {dir : Bool} (f : funded j.s) (h : Restored j.A x dir u a t) :
    ∀ z ∈ Set.Ico u a, ¬member j.A x z := by
  intro z hz m
  have l := (h.born.issued (h.held _ ⟨le_rfl,h.ordered⟩) (j.protocol f).heal).1
  unfold member at m
  rw [h.born.2.2.2 z hz,l] at m
  exact Kind.noConfusion m

/-- `turn` from `calm`, `pair` and `thick`. -/
theorem Urgent.turn_holds (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r c (dusk j v)) {T : Finset Time}
    (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ h : e.Refill v k a t w, h.unforged)
    (pair : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ h : e.Refill v k a t w, h.peers)
    (thick : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → e.Refill v k a t w → ∀ side,
      ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side →
        ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta →
          e.nearRoot r v T (grace r k) w)
    {s : Bool} {a' t' w' : Time} (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ dusk j v)
    (h : e.Refill v k a t w) (h' : e.Refill v (Support.walk s k 1) a' t' w')
    (side : h.openOn s) (full : ∀ z ∈ Set.Icc a t,
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).healing.val ≠ healSpan)
    (side' : h'.openOn (!s)) (link' : h'.lately (!s)) (date : o ∈ Set.Icc a t)
    (meet : j.contact (Seventeen.baseAt j.A e.y k) s o) (early : t' < o) (_ow : o < w') (wt : w' ≤ t)
    (gap : ∀ z ∈ Set.Icc w' t, ¬j.contact (Seventeen.baseAt j.A e.y k) s z) :
    e.nearRoot r v T (1172+268*front r s (Support.walk s k 1)) w' := by
  have budget : dusk j v ≤ v+60000000*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have big' {s t : Time} (st : s ≤ t) (z : Time) : z+s*j.s.high ≤ z+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have ll := lane.l
  have hh := lane.h
  have room : 0 < k := by omega
  have td : t ≤ dusk j v := h.act.before.le.trans hw
  have w'd : w' ≤ dusk j v := wt.trans td
  have t't : t' ≤ t := early.le.trans date.2
  have on : k < j.s.Q := kr.trans_le r.inside
  have span {x : Time} (xd : x ≤ dusk j v) {y : Time} (dy : dawn j v < y) :
      x ≤ y+((1549000:ℕ):Time)*j.s.high := by
    refine xd.trans ((?_ : dusk j v ≤ dawn j v+((1549000:ℕ):Time)*j.s.high).trans
      (add_le_add_left dy.le _))
    unfold dusk dawn
    rw [add_assoc,←add_mul]
    exact big' (by norm_num) _
  have early₂ {y : Time} (dy : dawn j v < y) : v+51190*j.s.high+2*j.s.high ≤ y := by
    refine le_trans ?_ dy.le
    unfold dawn
    rw [add_assoc,←add_mul]
    exact big' (by norm_num) _
  have pitch := step_beside (j:=j) (x:=e.y) (dir:=s) room
  have rear := step_beside (j:=j) (x:=e.y) (dir:= !s) room
  have back : near j.A (Seventeen.baseAt j.A e.y (Support.walk s k 1)) (!s) = Seventeen.baseAt j.A e.y k := by
    rw [←pitch]; exact opposite_pitch j _ s
  have mirror (z) : j.contact (Seventeen.baseAt j.A e.y (Support.walk s k 1)) (!s) z ↔
      j.contact (Seventeen.baseAt j.A e.y k) s z := by
    rw [←pitch]; exact opposite_contact
  obtain ⟨ml,mr,-,-⟩ := h.before q f init big lane (td.trans budget)
    (fun n o z y => out n o z ⟨y.1,y.2.trans td⟩) (pair kl kr hw h) kl kr side date meet
  -- the read that marked the refill
  have ends (z) (hz : z ∈ Set.Icc a t) (dir) (inner : ¬endCell dir (j.markAt (Seventeen.baseAt j.A e.y k) t).toHead) :
      ¬endCell dir (j.markAt (Seventeen.baseAt j.A e.y k) z).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f h.run hz.1 hz.2,←j.stored f h.run h.run.first le_rfl]
    exact inner
  obtain ⟨g,x,hit,⟨ax,xt⟩,shut,high⟩ := mark_cause h.run le_rfl h.run.first (span td h.after) h.timer
    (fun z hz => by
      have := (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) z)).healing.isLt
      have := full z hz
      omega) (calm kl kr hw h) h.cold side.1
  have ag : a ≤ g := by
    by_contra! first
    exact hit.stable a first ax h.fresh.born
  have gt : g ≤ t := hit.before.le.trans xt
  have mem : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) g)).kind = .member := h.run.live g ⟨ag,gt⟩
  have closed (dir) (inner : ¬endCell dir (j.markAt (Seventeen.baseAt j.A e.y k) g).toHead) :
      paired (repairCells (readAt j.fields (Seventeen.baseAt j.A e.y k) g)) dir := by
    by_contra no
    exact shut ⟨dir,(member_exposed _ _ mem).mpr ⟨no,inner⟩⟩
  have joined := read_link (closed s (ends g ⟨ag,gt⟩ s side.2.1))
  have gw : g < w' := by
    by_contra! late
    exact gap g ⟨late,gt⟩ joined
  -- the neighbour's last link was to an earlier member of this pitch
  have t'd : t' ≤ dusk j v := t't.trans td
  have stay (z) (hz : z ∈ Set.Icc a' t') (az : a ≤ z)
      (link : j.contact (Seventeen.baseAt j.A e.y k) s z) : False := by
    have test := q.row_tests on (t'd.trans budget)
    have age : Seventeen.young j.A (Seventeen.baseAt j.A e.y k) (v+51190*j.s.high) t' :=
      fun z z₀ z₁ other live => (Nat.le_add_right _ _).trans_lt
        (q.after_clearance f init big on ⟨z₀,z₁.trans (t'd.trans budget)⟩ other live)
    rw [←back] at test age
    refine side'.2.2 (link_holds f h'.run h'.fresh (early₂ h'.after) test age hz ((mirror z).mpr link)
      fun y hy => ?_)
    rw [back]
    exact h.run.live y ⟨az.trans hy.1,hy.2.trans t't⟩
  obtain ⟨l,ldate,near₀,lmeet⟩ := link'
  have lo : l < a := by
    by_contra! late
    exact stay l ldate late ((mirror l).mp lmeet)
  have tg : t' < g := by
    by_contra! old
    exact stay g ⟨(ldate.1.trans lo.le).trans ag,old⟩ ag joined
  have ends' (z) (hz : z ∈ Set.Icc a' t') :
      ¬endCell (!s) (j.markAt (Seventeen.baseAt j.A e.y (Support.walk s k 1)) z).toHead := by
    have inner := side'.2.1
    unfold endCell index at inner ⊢
    rw [j.stored f h'.run hz.1 hz.2,←j.stored f h'.run h'.run.first le_rfl]
    exact inner
  have peer (z) (hz : z ∈ Set.Icc a' t')
      (link : j.contact (Seventeen.baseAt j.A e.y (Support.walk s k 1)) (!s) z) :
      member j.A (Seventeen.baseAt j.A e.y k) z := by
    have := pair ml mr w'd h' (!s) side'.2.1 z hz link
    rwa [back] at this
  have lmem := peer l ldate lmeet
  have w'l : w' < l+268*j.s.high := by
    calc w' < t'+j.s.high := h'.act.short
      _ ≤ l+267*j.s.high+j.s.high := add_le_add_left near₀ _
      _ = _ := by ring
  have dl : dawn j v < l := h'.after.trans_le ldate.1
  -- the donor
  obtain ⟨dir,u,grant⟩ := h.born
  have dark := latent_before f grant
  obtain ⟨-,-,give,-,-⟩ := grant.born.issued (h.run.live a ⟨le_rfl,h.run.first⟩) (j.protocol f).heal
  have ua := grant.before
  have au : a < u+j.s.high := grant.short
  have lu : l < u := by
    by_contra! old
    exact dark l ⟨old,lo⟩ lmem
  have wait₁ : l+88*j.s.high ≤ a :=
    q.return_wait on dl.le ((h.run.first.trans td).trans budget) lmem lu.le ua.le (dark u ⟨le_rfl,ua⟩)
      (h.run.live a ⟨le_rfl,h.run.first⟩)
  have ga : g < a+268*j.s.high := gw.trans (w'l.trans (add_lt_add_left lo _))
  have stock := (h.run.until ag gt).grant j.clearClock (j.protocol f) h.fresh.born grant.born (by
    refine ga.trans_le (add_le_add_right ?_ a)
    have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
    calc 268*j.s.high = 134*(2*j.M.P.upper) := by change 268*j.M.P.upper = _; ring
      _ ≤ 134*(3*j.M.P.lower) := mul_le_mul_of_nonneg_left ratio zero_le
      _ = ((402:ℕ):Time)*j.M.P.lower := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((by norm_num : 402 ≤ 211188).trans (by decide : 211188 < Control.releaseDelay).le)) zero_le)
  have donor : dir = !s := by
    by_contra other
    have eq : dir = s := by cases dir <;> cases s <;> simp_all
    subst eq
    rw [pitch] at give
    have cold : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).decaying = false :=
      give.2.2.2.2.1
    have hot := side'.1
    rcases le_or_gt t' u with late|before
    · have same : j.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u =
          j.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) t' :=
        h'.act.held u late (ua.trans_le (ag.trans gw.le))
      rw [same] at cold
      exact Bool.noConfusion (cold.symm.trans hot)
    have a'u : a' ≤ u := ldate.1.trans lu.le
    have tail := h'.run.during a'u before.le le_rfl
    refine Bool.noConfusion ((open_hold tail ?_ (fun z hz => ?_)
      (delay_left (h'.run.until a'u before.le) (span (before.le.trans t'd) h'.after) h'.timer)
      (fun z hz => calm ml mr w'd h' z ⟨a'u.trans hz.1,hz.2⟩) (fun z y act hy => ?_) cold).symm.trans hot)
    · refine near₀.trans ((add_le_add_left lu.le _).trans ?_)
      exact big' (by norm_num) _
    · exact ((tail.until hz.1 hz.2).falls j.clearClock).trans_lt give.2.2.2.1
    have near₁ : u < z+j.s.high := hy.1.trans act.short
    have lz : l < z := by
      by_contra! old
      have : l+88*j.s.high < l+88*j.s.high := by
        calc l+88*j.s.high ≤ a := wait₁
          _ < u+j.s.high := au
          _ < z+j.s.high+j.s.high := add_lt_add_left near₁ _
          _ ≤ l+j.s.high+j.s.high := add_le_add_left (add_le_add_left old _) _
          _ = l+2*j.s.high := by ring
          _ ≤ _ := big' (by norm_num) _
      exact this.false
    have zt : z ≤ t' := act.before.le.trans hy.2
    have a'z : a' ≤ z := ldate.1.trans lz.le
    have here : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) z)).kind = .member :=
      h'.run.live z ⟨a'z,zt⟩
    refine ⟨!dir,(member_exposed _ _ here).mpr ⟨fun k₀ => ?_,ends' z ⟨a'z,zt⟩⟩⟩
    have link := read_link k₀
    have was := peer z ⟨a'z,zt⟩ link
    rcases le_or_gt a z with new|old
    · exact stay z ⟨a'z,zt⟩ new ((mirror z).mp link)
    have zu : z < u := by
      by_contra! mid
      exact dark z ⟨mid,old⟩ was
    have wait := q.return_wait on (dl.le.trans lz.le) ((h.run.first.trans td).trans budget) was zu.le ua.le
      (dark u ⟨le_rfl,ua⟩) (h.run.live a ⟨le_rfl,h.run.first⟩)
    have : z+88*j.s.high < z+88*j.s.high := by
      calc z+88*j.s.high ≤ a := wait
        _ < u+j.s.high := au
        _ < z+j.s.high+j.s.high := add_lt_add_left near₁ _
        _ = z+2*j.s.high := by ring
        _ ≤ _ := big' (by norm_num) _
    exact this.false
  subst donor
  -- the live higher neighbour is on the donor's pitch
  obtain ⟨dir,port,more,awake⟩ := high
  have inner : ¬endCell dir (j.markAt (Seventeen.baseAt j.A e.y k) g).toHead := fun k₀ => port ⟨mem,k₀⟩
  have look : (readAt j.fields (Seventeen.baseAt j.A e.y k) g).side dir =
      j.fields.repair (j.A.h (near j.A (Seventeen.baseAt j.A e.y k) dir) g) := by
    have addr : (Gap15.Fields.nearby (A:=j.A) (Seventeen.baseAt j.A e.y k) g).adjacent dir = true :=
      (closed dir inner).1
    change j.fields.repair ((Gap15.Fields.nearby (A:=j.A) (Seventeen.baseAt j.A e.y k) g).side dir) = _
    rw [Gap15.contactSite (A:=j.A) addr]
  have far : dir = !s := by
    by_contra other
    have eq : dir = s := by cases dir <;> cases s <;> simp_all
    subst eq
    rw [look,pitch,h'.act.held g tg.le gw] at awake
    have dies := (h'.fatal (calm ml mr w'd h')).1
    exact Bool.noConfusion ((show (j.cell (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) t')).2.death.dying
      = false from awake).symm.trans dies)
  subst far
  have mate : member j.A (Seventeen.baseAt j.A e.y (Support.walk (!s) k 1)) g := by
    have := pair kl kr hw h (!s) (by
      unfold endCell index at inner ⊢
      rw [j.stored f h.run ag gt] at inner
      rw [j.stored f h.run h.run.first le_rfl]
      exact inner) g ⟨ag,gt⟩ (read_link (closed _ inner))
    rwa [rear] at this
  rw [look,rear] at more
  rw [rear] at give stock
  change loadAt j.fields ⟨Seventeen.baseAt j.A e.y k,g⟩ <
    loadAt j.fields ⟨Seventeen.baseAt j.A e.y (Support.walk (!s) k 1),g⟩ at more
  have on' : Support.walk (!s) k 1 < j.s.Q := by
    cases s <;> simp only [Support.walk,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have ug : u ≤ g := ua.le.trans ag
  have gd : g ≤ dusk j v := gt.trans td
  have du : dawn j v < u := dl.trans lu
  have first : member j.A (Seventeen.baseAt j.A e.y (Support.walk (!s) k 1)) u := give.1
  have test := q.row_tests on' (gd.trans budget)
  obtain ⟨n,hn,no⟩ : ∃ n ∈ Set.Icc u g, ¬member j.A (Seventeen.baseAt j.A e.y (Support.walk (!s) k 1)) n := by
    by_contra! all
    have col : MemberRun j.A (Seventeen.baseAt j.A e.y (Support.walk (!s) k 1)) u g :=
      ⟨j.ground,ug,all,fun z hz => test.check (.inl rfl) (((dawn_late j v).trans du.le).trans hz.1) hz.2⟩
    have := col.falls j.clearClock
    omega
  obtain ⟨y,uy,yn,sw,gone,hist⟩ := firstExit (x:=Seventeen.baseAt j.A e.y (Support.walk (!s) k 1))
    (P:=fun q => (j.A.F q).kind = .member) j.ground.regular.right j.ground.regular.finite hn.1 first no
  have yg : y ≤ g := yn.trans hn.2
  have yd : y ≤ dusk j v := yg.trans gd
  have yw : y ≤ w' := yg.trans gw.le
  have wy : w' ≤ y+268*j.s.high := w'l.le.trans (add_le_add_left (lu.le.trans uy.le) _)
  have band : r.L ≤ Support.walk (!s) k 1 ∧ Support.walk (!s) k 1 < r.R := by
    by_contra o'
    refine gone (out _ ⟨on',by omega⟩ y ⟨?_,yd⟩).1
    exact ((le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
      (le_self_add.trans (dawn_late j v))))).trans du.le).trans uy.le
  have more {m : ℕ} (hm : m+268 ≤ 1172+268*front r s (Support.walk s k 1)) (z : Time) :
      z+(m:Time)*j.s.high+268*j.s.high ≤ z+((1172+268*front r s (Support.walk s k 1):ℕ):Time)*j.s.high := by
    rw [add_assoc,←add_mul]
    exact big' (by exact_mod_cast hm) _
  by_cases old : e.original v (Support.walk (!s) k 1) y
  · exact ⟨y,yw,wy.trans (le_trans (by simp) (more (m:=0) (by omega) y)),.inr ⟨_,band.1,band.2,old⟩⟩
  obtain ⟨c',x',h₂⟩ := q.refill_of_fall f init big band.2 (yd.trans budget)
    ⟨sw,gone,u,du.le,uy,fun q h => hist q h.1 h.2⟩ old
  have calm₂ := calm band.1 band.2 yd h₂
  obtain ⟨-,out₂,why⟩ := h₂.fatal calm₂
  rcases why with ⟨x₀,cut,thin⟩|hot
  · obtain ⟨o',ou',wo',root⟩ := thick band.1 band.2 yd h₂ x₀ cut thin
    refine ⟨o',ou'.trans yw,wy.trans ((add_le_add_left wo' _).trans (more ?_ _)),root⟩
    have small : min (front r true (Support.walk (!s) k 1)) (front r false (Support.walk (!s) k 1)) ≤
        front r s (Support.walk (!s) k 1) := by
      cases s
      · exact min_le_right _ _
      exact min_le_left _ _
    have two : front r s (Support.walk (!s) k 1) = front r s (Support.walk s k 1)+2 := by
      cases s <;> simp only [front,Bool.cond_true,Bool.cond_false,Support.walk,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true] at band ml mr ⊢ <;> omega
    unfold grace
    omega
  exfalso
  have cold : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y (Support.walk (!s) k 1)) u)).decaying = false :=
    give.2.2.2.2.1
  have ux : u ≤ x' := by
    by_contra! late
    have same : j.h (Seventeen.baseAt j.A e.y (Support.walk (!s) k 1)) u =
        j.h (Seventeen.baseAt j.A e.y (Support.walk (!s) k 1)) x' := h₂.act.held u late.le uy
    rw [same] at cold
    exact Bool.noConfusion (cold.symm.trans hot)
  have cu : c' ≤ u := by
    by_contra! late
    obtain ⟨dir,z,grant₂⟩ := h₂.born
    refine latent_before f grant₂ (max u z) ⟨le_max_right _ _,max_lt late grant₂.before⟩ ?_
    exact hist _ (le_max_left _ _) (max_lt uy (grant₂.before.trans_le
      (h₂.run.first.trans h₂.act.before.le)))
  have x'g : x' ≤ g := h₂.act.before.le.trans yg
  have long := hot_late h₂.run cu ux (span (x'g.trans gd) h₂.after) h₂.timer
    (fun z hz => (((h₂.run.during cu ux le_rfl).until hz.1 hz.2).falls j.clearClock).trans_lt give.2.2.2.1)
    (fun z hz => calm₂ z ⟨cu.trans hz.1,hz.2⟩) cold hot (fun z y₁ act hy => by
      refine test.check (.inl rfl) ?_ (act.before.le.trans (hy.2.trans x'g))
      refine (lt_of_add_lt_add_right (a:=j.s.high) (lt_of_le_of_lt ?_ (hy.1.trans act.short))).le
      refine le_trans ?_ ((early₂ du))
      rw [two_mul,←add_assoc]
      exact le_self_add) out₂
  have wait₂ := q.return_wait on' (du.le.trans ux) (gd.trans budget)
    (h₂.run.live x' ⟨h₂.run.first,le_rfl⟩) h₂.act.before.le yg gone mate
  have : l+305*j.s.high < l+305*j.s.high := by
    calc l+305*j.s.high = l+88*j.s.high+217*j.s.high := by ring
      _ ≤ a+217*j.s.high := add_le_add_left wait₁ _
      _ < u+j.s.high+217*j.s.high := add_lt_add_left au _
      _ = u+((130:ℕ):Time)*j.s.high+88*j.s.high := by push_cast; ring
      _ ≤ x'+88*j.s.high := add_le_add_left long _
      _ ≤ g := wait₂
      _ < l+268*j.s.high := gw.trans w'l
      _ ≤ _ := big' (by norm_num) _
  exact this.false

/-- `LocalFacts` without `turn`. -/
structure RefillFacts (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop where
  calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ h : e.Refill v k a t w, h.unforged
  pair : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ h : e.Refill v k a t w, h.peers
  thick : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → e.Refill v k a t w → ∀ side,
    ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side →
      ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta →
        e.nearRoot r v T (grace r k) w
  tips : ∀ {k a t w s}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ (h : e.Refill v k a t w), h.openOn s →
    (∃ o ∈ Set.Icc a t,
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) o)).healing.val = healSpan) → e.nearRoot r v T 1172 w

theorem Urgent.local_of (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r c (dusk j v)) {T : Finset Time}
    (h : e.RefillFacts r v T) : e.LocalFacts r v T :=
  ⟨h.calm,h.pair,h.thick,fun kl kr hw h₁ h₂ side full side' link date meet early ow wt gap =>
    q.turn_holds f init big lane out h.calm h.pair h.thick kl kr hw h₁ h₂ side full side' link date meet
      early ow wt gap,h.tips⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.return_wait
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Refill.fatal
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.turn_holds
