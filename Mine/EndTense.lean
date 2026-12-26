module

public import Mine.EndWorn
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

/-! What makes a member wait at an end. While our end cells are not linked to an arm of our own beyond the ends, a
member of a constant row that stays open for 349 dwells has 21 pitches behind it (`stub_left`, `stub_right`). So the
facts of `Mine/ShoreDeep` hold with no margin between the opening and the ends, and at most four pitches of an opening
of 42 can be open at once. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {a b c g i t u v w z : Time}
  {k l m n : ℕ} {side dir : Bool}

/-- Neither end cell is linked outward. -/
def tipsFree (j : Stage p d) (x : ℤ) (a b : Time) : Prop :=
  ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x 0) false w ∧
    ¬j.contact (Seventeen.baseAt j.A x (j.s.Q-1)) true w

theorem tipsFree.shorter (h : tipsFree j x a b) (ac : a ≤ c) (gb : g ≤ b) : tipsFree j x c g :=
  fun w hw => h w ⟨ac.trans hw.1,hw.2.trans gb⟩

/-- A member open for 349 dwells has 21 pitches behind it. -/
theorem Fixed.open_room (h : Fixed j x r a b) (free : tipsFree j x a b) (on : k < j.s.Q) (off : onward j.s k side)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc (a+41*j.s.high) c, ¬j.contact (Seventeen.baseAt j.A x k) side w)
    (long : a+390*j.s.high ≤ c) (cb : c ≤ b) :
    0 < k ∧ k+1 < j.s.Q ∧ if !side then k+21 < j.s.Q else 20 < k := by
  have aa : a ≤ a+41*j.s.high := le_self_add
  have big : a+41*j.s.high+349*j.s.high ≤ c := (le_of_eq (by ring)).trans long
  have ac : a+41*j.s.high ≤ c := le_self_add.trans big
  have part := h.cut aa ac cb
  have prun := run.during aa ac cb
  cases side
  · simp only [onward,Bool.false_eq_true,ite_false] at off
    have : k+21 < j.s.Q := by
      by_contra! tip
      obtain ⟨w,hw,meet⟩ := part.stub_right on off tip prun gap big
      exact (free w ⟨aa.trans hw.1,hw.2.trans cb⟩).2 meet
    exact ⟨off,by omega,by simpa using this⟩
  simp only [onward,ite_true] at off
  have : 20 < k := by
    by_contra! tip
    obtain ⟨w,hw,meet⟩ := part.stub_left off tip prun gap big
    exact (free w ⟨aa.trans hw.1,hw.2.trans cb⟩).1 meet
  exact ⟨by omega,off,by simpa using this⟩

/-- A member dying at i is linked on both sides from i+267 dwells on. -/
theorem Fixed.brim_rescued (h : Fixed j x r a b) (f : funded j.s) (free : tipsFree j x a b) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ v ∈ Set.Icc a b, frayed j x k v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).age.val))
    (early : a+518*j.s.high ≤ i) (last : i+267*j.s.high ≤ b)
    (dying : (j.cell (j.A.h (Seventeen.baseAt j.A x k) i)).2.death.dying = true) :
    ∀ w ∈ Set.Icc (i+267*j.s.high) b, ∀ side, onward j.s k side →
      j.contact (Seventeen.baseAt j.A x k) side w := by
  have big {s t : Time} (st : s ≤ t) : a+s*j.s.high ≤ a+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have ib : i ≤ b := le_self_add.trans last
  have ai : a ≤ i := le_self_add.trans early
  obtain ⟨c,ac,ci,ic,paid⟩ := dying_call (run.until ai ib)
    ((big (by norm_num)).trans early) dying
  have late : a+516*j.s.high ≤ c := by
    refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans_lt (early.trans_lt ic)
  have cb := ci.le.trans ib
  obtain ⟨side,off,cut,why⟩ := h.brim_charge f on run ⟨ac,cb⟩ paid
  have never (v) (hv : v ∈ Set.Icc (a+41*j.s.high) c) :
      ¬j.contact (Seventeen.baseAt j.A x k) side v := fun meet => cut (h.keep f on off run hv.1 hv.2 cb meet)
  obtain ⟨lo,hi,room⟩ := h.open_room free on off run never ((big (by norm_num)).trans late) cb
  have warm : a ≤ a+41*j.s.high := le_self_add
  have start : a+41*j.s.high ≤ c := (big (by norm_num)).trans late
  have part := h.cut warm start cb
  have prun := run.during warm start cb
  have open' : ∀ v ∈ Set.Icc (a+41*j.s.high) c,
      ¬j.contact (Seventeen.baseAt j.A x k) (!!side) v := fun v hv => by
    rw [Bool.not_not]; exact never v hv
  have deep := part.side_deep (dir:= !side) f lo hi room prun open' (by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans late)
  have rear := (part.side_thick (dir:= !side) (n:=0) f lo hi room prun open' (by
    rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans late) (by omega)).2 c ⟨by
      rw [add_assoc,←add_mul]
      exact (big (by norm_num)).trans late,le_rfl⟩
  rw [show walk (!side) k 0 = k by cases side <;> simp [walk]] at rear
  have hot : (j.fields.repair (j.h (Seventeen.baseAt j.A x k) c)).decaying = true := by
    rcases why with hot|thin|old
    · exact hot
    · exact absurd thin (not_le.mpr deep)
    exact (dry c ⟨ac,cb⟩ (.inl ⟨side,off,cut⟩) old).elim
  have front : ∃ v ∈ Set.Icc c (i+267*j.s.high), j.contact (Seventeen.baseAt j.A x k) side v := by
    by_contra! none
    have cl : c ≤ i+267*j.s.high := ci.le.trans le_self_add
    have dl : i+267*j.s.high ∈ Set.Icc a b := ⟨ac.trans cl,last⟩
    have fall := marked_falls (z:=a+41*j.s.high) (u:=c) f (run.until dl.1 dl.2) warm (by
        refine le_trans ?_ late
        rw [show a+41*j.s.high+j.s.high = a+42*j.s.high by ring]
        exact big (by norm_num)) cl
      (h.inner side on dl (run.live _ dl) off)
      (fun v hv => by
        rcases le_total v c with q|q
        · exact never v ⟨hv.1,q⟩
        exact none v ⟨q,hv.2⟩) hot
    refine absurd fall (not_lt.mpr ?_)
    exact add_le_add ci.le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  obtain ⟨v,hv,meet⟩ := front
  intro w hw side' off'
  by_cases same : side' = side
  · rw [same]
    exact h.keep f on off run (start.trans hv.1) (hv.2.trans hw.1) hw.2 meet
  have eq : side' = !side := by cases side' <;> cases side <;> simp_all
  rw [eq] at off' ⊢
  exact h.keep f on off' run start (hv.1.trans (hv.2.trans hw.1)) hw.2 rear

/-- It is not dying at i+269 dwells or later. -/
theorem Fixed.brim_awake (h : Fixed j x r a b) (f : funded j.s) (free : tipsFree j x a b) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ v ∈ Set.Icc a b, frayed j x k v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).age.val))
    (early : a+518*j.s.high ≤ i)
    (dying : (j.cell (j.A.h (Seventeen.baseAt j.A x k) i)).2.death.dying = true)
    (later : i+269*j.s.high ≤ w) (wb : w ≤ b) :
    (j.cell (j.A.h (Seventeen.baseAt j.A x k) w)).2.death.dying = false := by
  by_contra bad
  have ai : a ≤ i := le_self_add.trans early
  have first : i+267*j.s.high ≤ w :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans later
  have both := h.brim_rescued f free on run dry early (first.trans wb) dying
  have aw : a ≤ i+267*j.s.high := ai.trans le_self_add
  obtain ⟨c,ac,cw,wc,paid⟩ := dying_call (run.during aw first wb) (by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans later) (Bool.eq_true_of_not_eq_false bad)
  obtain ⟨side,off,cut,_⟩ := h.brim_charge f on run ⟨aw.trans ac,cw.le.trans wb⟩ paid
  exact cut (both c ⟨ac,cw.le.trans wb⟩ side off)

/-- A member that is read unsettled all the time in a constant stretch is read open early in it. -/
theorem Fixed.brim_exposed_late (h : Fixed j x r a b) (f : funded j.s) (free : tipsFree j x a b) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ n < j.s.Q, ∀ v ∈ Set.Icc a b, member j.A (Seventeen.baseAt j.A x n) v →
      frayed j x n v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x n) v)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x n) v)).age.val))
    (tense : ∀ z ∈ Set.Icc (a+520*j.s.high) b, ∃ i, i < z ∧ z < i+2*j.s.high ∧
      unsettled (readAt j.fields (Seventeen.baseAt j.A x k) i))
    (early : a+520*j.s.high ≤ t) (room : t+542*j.s.high ≤ b) :
    ∃ i, i < t ∧ t < i+2*j.s.high ∧ anyExposed (readAt j.fields (Seventeen.baseAt j.A x k) i) := by
  have tb : t ≤ b := le_self_add.trans room
  have big {s z : Time} (st : s ≤ z) : t+s*j.s.high ≤ t+z*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  obtain ⟨i,it,ti,open₁⟩ := tense t ⟨early,tb⟩
  refine ⟨i,it,ti,?_⟩
  by_contra shut
  have start {z i : Time} (hz : t ≤ z) (zi : z < i+2*j.s.high) : a+518*j.s.high ≤ i := by
    refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans_lt ((early.trans hz).trans_lt zi)
  have ai := start le_rfl ti
  have wide {s z : Time} (st : s ≤ z) : a+s*j.s.high ≤ a+z*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have di : i ∈ Set.Icc a b := ⟨le_self_add.trans ai,it.le.trans tb⟩
  have links (w) (hw : w ∈ Set.Icc i b) (side : Bool) (off : onward j.s k side) :
      j.contact (Seventeen.baseAt j.A x k) side w := by
    have m : (j.A.F (j.A.h (Seventeen.baseAt j.A x k) i)).kind = .member := run.live i di
    have inner := h.inner side on di m off
    have meet : j.contact (Seventeen.baseAt j.A x k) side i := by
      by_contra cut
      exact shut ⟨side,(member_exposed _ _ m).mpr ⟨fun q => cut (read_link q),inner⟩⟩
    exact h.keep f on off run ((wide (by norm_num)).trans ai) hw.1 hw.2 meet
  have culprit (u) (du : u ∈ Set.Icc i b)
      (q : unsettled (readAt j.fields (Seventeen.baseAt j.A x k) u)) : ∃ side, onward j.s k side ∧
      (j.cell (j.A.h (near j.A (Seventeen.baseAt j.A x k) side) u)).2.death.dying = true := by
    have date : u ∈ Set.Icc a b := ⟨di.1.trans du.1,du.2⟩
    have test := run.tests u date
    have m : (j.A.F (j.A.h (Seventeen.baseAt j.A x k) u)).kind = .member := run.live u date
    have closed : ¬anyExposed (readAt j.fields (Seventeen.baseAt j.A x k) u) := by
      rintro ⟨side,ex⟩
      obtain ⟨unpaired,free'⟩ := (member_exposed _ _ m).mp ex
      exact unpaired (link_port test (links u du side (h.onward_of on date m free'))).1
    obtain ⟨⟨side,ends,more⟩,none⟩ := q.resolve_left closed
    have off : onward j.s k side := h.onward_of on date m (fun q => ends ⟨m,q⟩)
    refine ⟨side,off,?_⟩
    by_contra awake
    refine none ⟨side,ends,more,?_⟩
    rw [(link_port test (links u du side off)).2]
    exact Bool.eq_false_of_not_eq_true awake
  have quits (side : Bool) (off : onward j.s k side) {u w} (iu : i ≤ u) (uw : u+269*j.s.high ≤ w) (wb : w ≤ b)
      (dying : (j.cell (j.A.h (near j.A (Seventeen.baseAt j.A x k) side) u)).2.death.dying = true) :
      (j.cell (j.A.h (near j.A (Seventeen.baseAt j.A x k) side) w)).2.death.dying = false := by
    obtain ⟨n,on',site⟩ := beside_in (j:=j) (x:=x) side on off
    have m := run.live i di
    have peer := h.peer f on' di site m (h.inner side on di m off) (links i ⟨le_rfl,di.2⟩ side off)
    rw [site] at dying ⊢
    exact h.brim_awake f free on' peer (fun v hv => dry n on' v hv (peer.live v hv))
      (ai.trans iu) dying uw wb
  have d₁ : t+271*j.s.high ∈ Set.Icc t b := ⟨le_self_add,(big (by norm_num)).trans room⟩
  have d₂ : t+542*j.s.high ∈ Set.Icc t b := ⟨le_self_add,room⟩
  have gap {u w : Time} {s z : Time} (uu : u < t+s*j.s.high) (ww : t+z*j.s.high < w+2*j.s.high)
      (sz : s+271 = z) : u+269*j.s.high ≤ w := by
    refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
    rw [add_assoc,←add_mul]
    refine lt_trans (add_lt_add_left uu _) (lt_of_le_of_lt (le_of_eq ?_) ww)
    rw [←sz]; ring
  obtain ⟨u₁,h₁,g₁,q₁⟩ := tense _ ⟨early.trans d₁.1,d₁.2⟩
  obtain ⟨u₂,h₂,g₂,q₂⟩ := tense _ ⟨early.trans d₂.1,d₂.2⟩
  have far₁ := gap (s:=0) (by rwa [zero_mul,add_zero]) g₁ (by norm_num)
  have far₂ := gap h₁ g₂ (by norm_num)
  have i₁ : i ≤ u₁ := le_self_add.trans far₁
  have i₂ : u₁ ≤ u₂ := le_self_add.trans far₂
  have b₁ := h₁.le.trans d₁.2
  have b₂ := h₂.le.trans d₂.2
  obtain ⟨s₀,o₀,e₀⟩ := culprit i ⟨le_rfl,di.2⟩ open₁
  obtain ⟨s₁,o₁,e₁⟩ := culprit u₁ ⟨i₁,b₁⟩ q₁
  obtain ⟨s₂,o₂,e₂⟩ := culprit u₂ ⟨i₁.trans i₂,b₂⟩ q₂
  have n₁ : s₁ ≠ s₀ := by
    rintro rfl
    exact Bool.noConfusion ((quits s₁ o₁ le_rfl far₁ b₁ e₀).symm.trans e₁)
  have n₂ : s₂ ≠ s₀ := by
    rintro rfl
    exact Bool.noConfusion ((quits s₂ o₂ le_rfl (far₁.trans i₂) b₂ e₀).symm.trans e₂)
  have n₃ : s₂ ≠ s₁ := by
    rintro rfl
    exact Bool.noConfusion ((quits s₂ o₂ i₁ far₂ b₂ e₁).symm.trans e₂)
  clear o₀ o₁ o₂ e₀ e₁ e₂
  cases s₀ <;> cases s₁ <;> cases s₂ <;> simp_all

/-- A member read open late in a constant stretch was open on that side all along. -/
theorem Fixed.brim_side (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b) (date : i ∈ Set.Icc a b)
    (ex : anyExposed (readAt j.fields (Seventeen.baseAt j.A x k) i)) :
    ∃ side, onward j.s k side ∧
      ∀ v ∈ Set.Icc (a+41*j.s.high) i, ¬j.contact (Seventeen.baseAt j.A x k) side v := by
  obtain ⟨side,ex⟩ := ex
  have m : (j.A.F (j.A.h (Seventeen.baseAt j.A x k) i)).kind = .member := run.live i date
  obtain ⟨bare,free⟩ := (member_exposed _ _ m).mp ex
  have off : onward j.s k side := h.onward_of on date m free
  exact ⟨side,off,fun v hv meet =>
    bare (link_port (run.tests i date) (h.keep f on off run hv.1 hv.2 date.2 meet)).1⟩

/-- Two members at most 21 pitches apart are not both open on the same side for 308 dwells. -/
theorem Fixed.brim_one_open (h : Fixed j x r a b) (kl : k < l) (on : l < j.s.Q) (close : l ≤ k+21)
    (long : a+349*j.s.high ≤ b) (offk : onward j.s k side) (offl : onward j.s l side)
    (rk : MemberRun j.A (Seventeen.baseAt j.A x k) a b) (rl : MemberRun j.A (Seventeen.baseAt j.A x l) a b)
    (one : ∀ t ∈ Set.Icc (a+41*j.s.high) (a+349*j.s.high), ¬j.contact (Seventeen.baseAt j.A x k) side t)
    (two : ∀ t ∈ Set.Icc (a+41*j.s.high) (a+349*j.s.high), ¬j.contact (Seventeen.baseAt j.A x l) side t) :
    False := by
  have total : a+41*j.A.M.P.upper+308*j.A.M.P.upper = a+349*j.A.M.P.upper := by ring
  have aa : a ≤ a+41*j.A.M.P.upper := le_self_add
  have whole (z) (hz : z ∈ Set.Icc (a+41*j.A.M.P.upper) (a+349*j.A.M.P.upper)) : z ∈ Set.Icc a b :=
    ⟨aa.trans hz.1,hz.2.trans long⟩
  have mid : a+41*j.A.M.P.upper+42*j.A.M.P.upper ≤ a+349*j.A.M.P.upper := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨n,rfl⟩ : ∃ n, l = k+n+1 := ⟨l-k-1,by omega⟩
  cases side
  · have dead := island_recent (A:=j.A) (x:=Seventeen.baseAt j.A x k) (j:=true) (n:=n)
      (a:=a+41*j.A.M.P.upper) (t:=a+349*j.A.M.P.upper) (actualPurge j) j.ground (actualStrict j).watch
      (by unfold delta; omega) (rk.during (aa.trans le_self_add) mid long).run
      (fun m hm z lo hi => by
        rw [stepTo_base]
        exact inspect (h.safe (k+m) (by omega)) (aa.trans (le_self_add.trans lo)) (hi.trans long))
      (fun z lo hi => by
        rw [stepTo_base]
        intro meet
        have back := opposite_contact.mpr (show j.contact (Seventeen.baseAt j.A x (k+n)) true z from meet)
        rw [forward_site] at back
        exact two z ⟨lo,hi⟩ back)
      (fun z lo hi => one z ⟨lo,hi⟩)
      (fun z lo hi => h.inner false (by omega) (whole z ⟨lo,hi⟩) (rk.live z (whole z ⟨lo,hi⟩)) offk)
      (fun z lo hi => rk.live z (whole z ⟨lo,hi⟩))
    rw [total] at dead
    exact lt_irrefl _ dead
  have dead := island_recent (A:=j.A) (x:=Seventeen.baseAt j.A x (k+n+1)) (j:=false) (n:=n)
    (a:=a+41*j.A.M.P.upper) (t:=a+349*j.A.M.P.upper) (actualPurge j) j.ground (actualStrict j).watch
    (by unfold delta; omega) (rl.during (aa.trans le_self_add) mid long).run
    (fun m hm z lo hi => by
      rw [show k+n+1 = k+n+1-m+m by omega,stepTo_back]
      exact inspect (h.safe (k+n+1-m) (by omega)) (aa.trans (le_self_add.trans lo)) (hi.trans long))
    (fun z lo hi => by
      rw [show k+n+1 = k+1+n by omega,stepTo_back]
      intro meet
      have back := opposite_contact.mpr (show j.contact (Seventeen.baseAt j.A x (k+1)) false z from meet)
      rw [prior_site] at back
      exact one z ⟨lo,hi⟩ back)
    (fun z lo hi => two z ⟨lo,hi⟩)
    (fun z lo hi => h.inner true on (whole z ⟨lo,hi⟩) (rl.live z (whole z ⟨lo,hi⟩)) offl)
    (fun z lo hi => rl.live z (whole z ⟨lo,hi⟩))
  rw [total] at dead
  exact lt_irrefl _ dead

/-- Five pitches of the opening cannot all have been read open near the end of one constant stretch. -/
theorem Fixed.brim_no_five (h : Fixed j x r c t) (f : funded j.s) (long : c+351*j.s.high ≤ t)
    (P : Fin 5 → ℕ) (inj : Function.Injective P) (lo : ∀ n, r.L ≤ P n) (hi : ∀ n, P n < r.R)
    (run : ∀ n, MemberRun j.A (Seventeen.baseAt j.A x (P n)) c t)
    (ex : ∀ n, ∃ i, i < t ∧ t < i+2*j.s.high ∧
      anyExposed (readAt j.fields (Seventeen.baseAt j.A x (P n)) i)) : False := by
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have ins (n) : P n < j.s.Q := (hi n).trans_le r.inside
  have way (n) : ∃ side, onward j.s (P n) side ∧ ∀ v ∈ Set.Icc (c+41*j.s.high) (c+349*j.s.high),
      ¬j.contact (Seventeen.baseAt j.A x (P n)) side v := by
    obtain ⟨i,it,ti,open'⟩ := ex n
    have late : c+349*j.s.high ≤ i := by
      refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
      rw [add_assoc,←add_mul]
      exact (le_of_eq (by norm_num)).trans_lt (long.trans_lt ti)
    obtain ⟨side,off,cut⟩ := h.brim_side f (ins n) (run n) ⟨le_self_add.trans late,it.le⟩ open'
    exact ⟨side,off,fun v hv => cut v ⟨hv.1,hv.2.trans late⟩⟩
  choose S off cut using way
  have wide := r.ends
  unfold delta at wide
  have pair (m n : Fin 5) (lt : P m < P n) (close : P n ≤ P m+21) (same : S m = S n) : False :=
    h.brim_one_open lt (ins n) close ((big (by norm_num)).trans long) (off m) (same ▸ off n) (run m) (run n)
      (cut m) (by rw [same]; exact cut n)
  let F : Fin 5 → Bool × Fin 2 := fun n => (S n,⟨(P n-r.L)/21,by have := lo n; have := hi n; omega⟩)
  obtain ⟨m,n,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simp)
  have sides : S m = S n := congrArg Prod.fst same
  have cells : (P m-r.L)/21 = (P n-r.L)/21 := congrArg (fun z => (Prod.snd z).val) same
  have := lo m
  have := lo n
  rcases lt_trichotomy (P m) (P n) with lt|eq|gt
  · exact pair m n lt (by omega) sides
  · exact ne (inj eq)
  exact pair n m gt (by omega) sides.symm
end
end Gacs.Paper.Frontier.Stage.Support

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i : ℕ} {a b t v : Time}

/-- Five worn losses, one after another, are impossible within 1,549,000 dwells. -/
theorem Urgent.brim_no_five_worn (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) {S P : Fin 5 → _} {G C B W : Fin 5 → Time}
    (worn : ∀ n, e.Worn r (S n) (G n) (C n) (B n) (W n) (P n))
    (order : ∀ n n', n < n' → W n ≤ C n') (start : v+51190*j.s.high ≤ C 0)
    (last : ∀ n, W n ≤ t) (budget : t ≤ v+60000000*j.s.high)
    (span : t ≤ C 0+((1549000:ℕ):Time)*j.s.high) (out : e.planted r a t)
    (dry : ∀ z ∈ Set.Icc (C 0) (G 0), ∀ k, r.L ≤ k → k < r.R → ¬e.forged k z)
    (free : tipsFree j e.y (C 0) (G 0)) : False := by
  have GB (n) : G n ≤ B n := by rw [←(worn n).mark]; exact le_self_add
  have BW (n) : B n ≤ W n := (worn n).read.le
  have CG (n) : C n+1134*j.s.high = G n := by
    have h : C n+1134*j.s.high+266*j.s.high = G n+266*j.s.high := by
      rw [(worn n).mark,←(worn n).long]; ring
    exact add_right_cancel h
  have CW (n) : C n ≤ W n := (le_self_add.trans (CG n).le).trans ((GB n).trans (BW n))
  have GT (n) : G n ≤ t := (GB n).trans ((BW n).trans (last n))
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add budget
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  rw [ps] at rows
  have after (n) : C 0 ≤ C n := by
    rcases eq_or_ne n 0 with rfl|ne
    · exact le_rfl
    exact (CW 0).trans (order 0 n (Fin.pos_of_ne_zero ne))
  have tops (n) : G 0 ≤ G n := by rw [←CG 0,←CG n]; exact add_le_add_left (after n) _
  have near₀ (n) : G n ≤ C 0+((1549000:ℕ):Time)*j.s.high := (GT n).trans span
  have run (n) : MemberRun j.A (Seventeen.baseAt j.A e.y (P n)) (C 0) (G n) := by
    have on : P n < j.s.Q := (worn n).hi.trans_le r.inside
    refine spent_resident f ((rows _ on).narrow start (GT n))
      (q.band_young f init big (worn n).hi start ((GT n).trans budget))
      ((after n).trans (le_self_add.trans (CG n).le)) ((near₀ n).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ?_ (worn n).spent
    have on' := (worn n).fixed
    refine (on'.run on ⟨on'.order,le_rfl⟩ (worn n).live).live _ ⟨le_self_add.trans (CG n).le,GB n⟩
  have differ (n n' : Fin 5) (h : n < n') : P n ≠ P n' := by
    intro eq
    refine (worn n).gone ?_
    rw [eq]
    exact (run n').live _ ⟨(after n).trans (CW n),(order n n' h).trans (le_self_add.trans (CG n').le)⟩
  have inj : Function.Injective P := by
    intro n n' eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact differ n n' h eq
    exact differ n' n h eq.symm
  have big {s t : Time} (st : s ≤ t) : C 0+s*j.s.high ≤ C 0+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have first := (worn 0).fixed.cut le_rfl (le_self_add.trans (CG 0).le) (GB 0)
  have mid : C 0+524*j.s.high ≤ G 0 := (big (by norm_num)).trans (CG 0).le
  have ac : a ≤ C 0 := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans start)))
  have dry₀ : ∀ n < j.s.Q, ∀ z ∈ Set.Icc (C 0) (G 0), member j.A (Seventeen.baseAt j.A e.y n) z →
      Support.frayed j e.y n z →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y n) z)).age.val) := by
    intro n on z hz live fray old
    have top := hz.2.trans (GT 0)
    by_cases band : r.L ≤ n ∧ n < r.R
    · exact dry z hz n band.1 band.2 ⟨live,old,fray⟩
    exact q.near_dry clear ⟨on,by omega⟩
      ⟨ac.trans hz.1,(top.trans budget).trans q.room.le⟩ (top.trans budget)
      (fun n o z' y => out n o z' ⟨y.1,y.2.trans top⟩) old
  refine (first.cut le_rfl le_self_add mid).brim_no_five f (big (by norm_num)) P inj
    (fun n => (worn n).lo) (fun n => (worn n).hi)
    (fun n => (run n).until le_self_add (mid.trans (tops n))) (fun n => ?_)
  refine first.brim_exposed_late f free ((worn n).hi.trans_le r.inside)
    ((run n).until (le_self_add.trans (CG 0).le) (tops n)) dry₀ (fun z hz => ?_) (big (by norm_num)) ?_
  · obtain ⟨i,_,lt,gt,open'⟩ := spent_open (run n) (near₀ n) (worn n).spent
      ((big (by norm_num)).trans hz.1) (hz.2.trans (tops n))
    exact ⟨i,lt,gt,open'⟩
  rw [add_assoc,←add_mul]
  exact (big (by norm_num)).trans (CG 0).le
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.brim_no_five_worn
