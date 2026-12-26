module

public import Mine.EndTense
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

/-- The depth stored in a member with at most n pitches of the row beyond it on that side is at most n+1: the count
stops at the end cell, whatever stands beyond it. -/
theorem Fixed.stub_thin (h : Fixed j x r a b) (f : funded j.s) : ∀ n k t, k < j.s.Q →
    (if side then j.s.Q ≤ k+n+1 else k ≤ n) → member j.A (Seventeen.baseAt j.A x k) t →
    a+((n+1:ℕ):Time)*(2*j.s.high) ≤ t → t ≤ b → depthAt j.A (Seventeen.baseAt j.A x k) t side ≤ n+1 := by
  intro n
  induction n with
  | zero =>
    intro k t on tip live lo hi
    by_contra! deep
    have two : a+2*j.s.high ≤ t := by simpa using lo
    have at₀ : a ≤ t := le_self_add.trans two
    have act : (atCell j.A ⟨Seventeen.baseAt j.A x k,t⟩).kind.live := by
      rw [show (atCell j.A ⟨Seventeen.baseAt j.A x k,t⟩).kind = .member from live]; trivial
    obtain ⟨u,ut,near₀,-,-,inner,-⟩ := depth_step (n:=0) j.ground (actualStrict j).watch
      (inspect (h.safe k on) at₀ hi) act (by
        refine le_trans ?_ (le_add_self.trans two)
        exact le_mul_of_one_le_left zero_le (by norm_num)) deep
    have au : a ≤ u := le_of_add_le_add_right (two.trans near₀.le)
    have date : u ∈ Set.Icc a b := ⟨au,ut.le.trans hi⟩
    have off := h.onward_of on date ((h.run on ⟨at₀,hi⟩ live).live u date) inner
    cases side <;> simp only [onward,Bool.false_eq_true,ite_false,ite_true] at tip off <;> omega
  | succ n ih =>
    intro k t on tip live lo hi
    by_contra! deep
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    have two : 2*j.s.high ≤ t := le_add_self.trans lo
    have at₀ : a ≤ t := le_self_add.trans (le_self_add.trans lo)
    have act : (atCell j.A ⟨Seventeen.baseAt j.A x k,t⟩).kind.live := by
      rw [show (atCell j.A ⟨Seventeen.baseAt j.A x k,t⟩).kind = .member from live]; trivial
    obtain ⟨u,ut,near₀,more,sib,inner,-⟩ := depth_step (n:=n+1) j.ground (actualStrict j).watch
      (inspect (h.safe k on) at₀ hi) act (by
        refine le_trans ?_ two
        exact le_mul_of_one_le_left zero_le (by norm_num)) deep
    have back : a+((n+1:ℕ):Time)*(2*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans near₀.le)
    have date : u ∈ Set.Icc a b := ⟨le_self_add.trans back,ut.le.trans hi⟩
    have me := (h.run on ⟨at₀,hi⟩ live).live u date
    have off := h.onward_of on date me inner
    have step {m : ℕ} (on' : m < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A x k) side = Seventeen.baseAt j.A x m)
        (tip' : if side then j.s.Q ≤ m+n+1 else m ≤ n) : False := by
      have peer := (h.peer f on' date eq me inner sib).live u date
      have := ih m u on' tip' peer back date.2
      rw [eq] at more
      omega
    cases side
    · simp only [onward,Bool.false_eq_true,ite_false] at tip off
      obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      exact step (m:=i) (by omega) (prior_site j.A x i) (by simp only [Bool.false_eq_true,ite_false]; omega)
    simp only [onward,ite_true] at tip off
    exact step (m:=k+1) off (forward_site j.A x k) (by simp only [ite_true]; omega)

/-- A member open for 349 dwells has 21 pitches of the row behind it, even if an arm of its own is linked to the end
cell. -/
theorem Fixed.open_room_w (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q) (off : onward j.s k side)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc (a+41*j.s.high) c, ¬j.contact (Seventeen.baseAt j.A x k) side w)
    (long : a+390*j.s.high ≤ c) (cb : c ≤ b) :
    0 < k ∧ k+1 < j.s.Q ∧ if !side then k+21 < j.s.Q else 20 < k := by
  have big {s t : Time} (st : s ≤ t) : a+s*j.s.high ≤ a+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have key : if !side then k+21 < j.s.Q else 20 < k := by
    by_contra tip
    have thin (t : Time) (lo : a+42*j.s.high ≤ t) (hi : t ≤ b) :
        depthAt j.A (Seventeen.baseAt j.A x k) t (!side) ≤ 21 := by
      refine h.stub_thin f (side:= !side) 20 k t on ?_ (run.live t ⟨le_self_add.trans lo,hi⟩) ?_ hi
      · cases side <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at tip ⊢ <;> omega
      refine le_trans (le_of_eq ?_) lo
      push_cast; ring
    have start : a+42*j.s.high ≤ c := (big (by norm_num)).trans long
    obtain ⟨i,ci,it,no⟩ := (actualPurge j).interrupt (run.during (le_self_add : a ≤ a+42*j.s.high) start cb).run (by
      refine le_trans (le_of_eq ?_) ((big (show (308:Time) ≤ 390 by norm_num)).trans long)
      change a+42*j.s.high+266*j.s.high = _
      ring)
    have ib := it.trans cb
    have m : (atCell j.A ⟨Seventeen.baseAt j.A x k,i⟩).kind = .member := run.live i ⟨le_self_add.trans ci,ib⟩
    have live : (atCell j.A ⟨Seventeen.baseAt j.A x k,i⟩).kind.live := by rw [m]; trivial
    refine no ⟨side,⟨live,fun g => gap i ⟨(big (by norm_num)).trans ci,it⟩ (paired_sibling g.1),?_⟩,.inl ?_⟩
    · intro g
      change protectedNow (atCell j.A ⟨Seventeen.baseAt j.A x k,i⟩) side at g
      rcases g with ⟨_,tip'⟩|⟨ext,_⟩|⟨⟨n,g⟩,_⟩|⟨g,_⟩
      · refine h.inner side on ⟨le_self_add.trans ci,ib⟩ m ?_ tip'
        cases side <;> simpa [onward] using off
      · simp [m,Kind.extension] at ext
      · exact Kind.noConfusion (m.symm.trans g)
      exact Kind.noConfusion (m.symm.trans g)
    exact thin i ci ib
  cases side
  · simp only [onward,Bool.false_eq_true,ite_false] at off
    simp only [Bool.not_false,ite_true] at key
    exact ⟨off,by omega,by simpa using key⟩
  simp only [onward,ite_true] at off
  simp only [Bool.not_true,Bool.false_eq_true,ite_false] at key
  exact ⟨by omega,off,by simpa using key⟩

theorem Fixed.brim_charge_w (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b) (date : i ∈ Set.Icc a b)
    (paid : Control.purgeHere (j.readControl (Seventeen.baseAt j.A x k) i) ∨
      Control.marksKill (j.readControl (Seventeen.baseAt j.A x k) i)) :
    ∃ side, onward j.s k side ∧ ¬j.contact (Seventeen.baseAt j.A x k) side i ∧
      ((j.readControl (Seventeen.baseAt j.A x k) i).center.2.decaying = true ∨
        ((j.readControl (Seventeen.baseAt j.A x k) i).center.2.depth (!side)).val ≤ delta ∨
        ((j.fields.repair (j.h (Seventeen.baseAt j.A x k) i)).doomed = true ∧
          j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) i)).age.val)) := by
  have live := run.live i date
  have m : (j.readControl (Seventeen.baseAt j.A x k) i).center.2.kind = .member := live
  rcases paid with ⟨side,blocked,bare,why⟩|⟨hot,side,_,apart,bare⟩
  · have bare := Control.purge_member _ m bare
    have off : onward j.s k side := h.onward_of on date live (fun q => bare (.inl ⟨m,q⟩))
    refine ⟨side,off,fun meet => ?_,?_⟩
    · obtain ⟨n,on',site⟩ := beside_in (j:=j) (x:=x) side on off
      have mate := (h.peer f on' date site live (h.inner side on date live off) meet).live i date
      obtain ⟨pair,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
        (run.tests i date) meet
      refine blocked ⟨⟨pair.1,pair.2⟩,fun _ => ?_⟩
      rw [site] at read
      exact (congrArg (fun z : Repair j.s => z.kind) read).trans mate
    rcases why with thin|kind|final
    · exact .inr (.inl thin)
    · exact (kind m).elim
    exact .inr (.inr final)
  refine ⟨side,h.onward_of on date live (fun q => bare (.inl ⟨m,q⟩)),fun meet => ?_,.inl hot⟩
  have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground (run.tests i date) meet).1
  exact apart ⟨pair.1,pair.2⟩

/-- A member dying at i is linked on both sides from i+267 dwells on. -/
theorem Fixed.brim_rescued_w (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ v ∈ Set.Icc a b, (∃ side, onward j.s k side ∧ ¬j.contact (Seventeen.baseAt j.A x k) side v) →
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
  obtain ⟨side,off,cut,why⟩ := h.brim_charge_w f on run ⟨ac,cb⟩ paid
  have never (v) (hv : v ∈ Set.Icc (a+41*j.s.high) c) :
      ¬j.contact (Seventeen.baseAt j.A x k) side v := fun meet => cut (h.keep f on off run hv.1 hv.2 cb meet)
  obtain ⟨lo,hi,room⟩ := h.open_room_w f on off run never ((big (by norm_num)).trans late) cb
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
    exact (dry c ⟨ac,cb⟩ ⟨side,off,cut⟩ old).elim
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
theorem Fixed.brim_awake_w (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ v ∈ Set.Icc a b, (∃ side, onward j.s k side ∧ ¬j.contact (Seventeen.baseAt j.A x k) side v) →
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
  have both := h.brim_rescued_w f on run dry early (first.trans wb) dying
  have aw : a ≤ i+267*j.s.high := ai.trans le_self_add
  obtain ⟨c,ac,cw,wc,paid⟩ := dying_call (run.during aw first wb) (by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans later) (Bool.eq_true_of_not_eq_false bad)
  obtain ⟨side,off,cut,_⟩ := h.brim_charge_w f on run ⟨aw.trans ac,cw.le.trans wb⟩ paid
  exact cut (both c ⟨ac,cw.le.trans wb⟩ side off)

/-- A member that is read unsettled all the time in a constant stretch is read open early in it. -/
theorem Fixed.brim_exposed_late_w (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ n < j.s.Q, ∀ v ∈ Set.Icc a b, member j.A (Seventeen.baseAt j.A x n) v →
      (∃ side, onward j.s n side ∧ ¬j.contact (Seventeen.baseAt j.A x n) side v) →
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
    exact h.brim_awake_w f on' peer (fun v hv => dry n on' v hv (peer.live v hv))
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

/-- The member of pitch k is doomed beyond age U-2Q and not linked on one of its sides within the row. -/
def torn (e : j.RecoveryWindow) (k : ℕ) (t : Time) : Prop :=
  (member j.A (Seventeen.baseAt j.A e.y k) t ∧
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).doomed = true ∧
    j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val) ∧ ∃ side, onward j.s k side ∧ ¬j.contact (Seventeen.baseAt j.A e.y k) side t
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
