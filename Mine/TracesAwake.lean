module

public import Mine.TracesPass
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

/-! While the set of members does not change, a neighbour that is dying at one date is not dying 269 dwells
later: it would be dead, or it has been linked on both sides, and that is final. So a member that is always
read unsettled is read open. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {r : Rims j.s} {a b c g i t u v w : Time}
  {k m n : ℕ}

/-- A dying member was charged at the call that wrote its state. -/
theorem dying_call (run : MemberRun j.A y a t) (long : a+2*j.s.high ≤ t)
    (dying : (j.cell (j.A.h y t)).2.death.dying = true) :
    ∃ i, a ≤ i ∧ i < t ∧ t < i+2*j.s.high ∧
      (Control.purgeHere (j.readControl y i) ∨ Control.marksKill (j.readControl y i)) := by
  obtain ⟨i,ai,it,near₀,auth⟩ := run.latest long
  refine ⟨i,ai,it,near₀,?_⟩
  have m : (j.readControl y i).center.2.kind = .member := run.live i ⟨ai,it.le⟩
  have life : Control.timerOut (j.readControl y i) = some (j.cell (j.A.h y t)).2.death :=
    ((j.physical (atTime j.h i) y _ auth).survivor (run.active ⟨ai,it.le⟩)
    (run.active ⟨run.first,le_rfl⟩)).1
  by_cases paid : Control.charged (j.readControl y i)
  · exact active_causes m paid
  rw [Control.timerOut,ite_eq_right paid] at life
  rw [←Option.some.inj life] at dying
  exact Bool.noConfusion dying

/-- The neighbour pitch of an inner one. -/
theorem beside (dir : Bool) (lo : 0 < k) (hi : k+1 < j.s.Q) : ∃ m < j.s.Q,
    near j.A (Seventeen.baseAt j.A x k) dir = Seventeen.baseAt j.A x m ∧ k ≤ m+1 ∧ m ≤ k+1 := by
  cases dir
  · exact ⟨k-1,by omega,by
      obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      rw [prior_site]; rfl,by omega,by omega⟩
  exact ⟨k+1,by omega,forward_site j.A x k,by omega,by omega⟩

/-- A linked member is not charged: only an open side can charge it. -/
theorem Fixed.charge_open (h : Fixed j x r a b) (f : funded j.s) (lo : 0 < k) (hi : k+1 < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b) (date : i ∈ Set.Icc a b)
    (paid : Control.purgeHere (j.readControl (Seventeen.baseAt j.A x k) i) ∨
      Control.marksKill (j.readControl (Seventeen.baseAt j.A x k) i)) :
    ∃ side, ¬j.contact (Seventeen.baseAt j.A x k) side i ∧
      ((j.readControl (Seventeen.baseAt j.A x k) i).center.2.decaying = true ∨
        ((j.readControl (Seventeen.baseAt j.A x k) i).center.2.depth (!side)).val ≤ delta ∨
        ((j.fields.repair (j.h (Seventeen.baseAt j.A x k) i)).doomed = true ∧
          j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) i)).age.val)) := by
  have live := run.live i date
  have m : (j.readControl (Seventeen.baseAt j.A x k) i).center.2.kind = .member := live
  have inner (side : Bool) := h.inner side (by omega) date live (by cases side <;> simp <;> omega)
  rcases paid with ⟨side,blocked,_,why⟩|⟨hot,side,_,apart,_⟩
  · refine ⟨side,fun meet => ?_,?_⟩
    · obtain ⟨n,on,site,_⟩ := beside (j:=j) (x:=x) side lo hi
      have mate := (h.peer f on date site live (inner side) meet).live i date
      obtain ⟨pair,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
        (run.tests i date) meet
      refine blocked ⟨⟨pair.1,pair.2⟩,fun _ => ?_⟩
      rw [site] at read
      exact (congrArg (fun z : Repair j.s => z.kind) read).trans mate
    rcases why with thin|kind|final
    · exact .inr (.inl thin)
    · exact (kind m).elim
    exact .inr (.inr final)
  refine ⟨side,fun meet => ?_,.inl hot⟩
  have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground (run.tests i date) meet).1
  exact apart ⟨pair.1,pair.2⟩

/-- A member dying at i is linked on both sides from i+267 dwells on. -/
theorem Fixed.rescued (h : Fixed j x r a b) (f : funded j.s) (lo : 21 < k) (hi : k+22 < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ v ∈ Set.Icc a b, frayed j x k v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).age.val))
    (width : r.R ≤ r.L+21)
    (tied : ∀ n, n+1 < j.s.Q → (n+1 < r.L ∨ r.R ≤ n) → ∀ w ∈ Set.Icc a b,
      j.contact (Seventeen.baseAt j.A x n) true w)
    (early : a+436*j.s.high ≤ i) (last : i+267*j.s.high ≤ b)
    (dying : (j.cell (j.A.h (Seventeen.baseAt j.A x k) i)).2.death.dying = true) :
    ∀ w ∈ Set.Icc (i+267*j.s.high) b, ∀ side, j.contact (Seventeen.baseAt j.A x k) side w := by
  have big {s t : Time} (st : s ≤ t) : a+s*j.s.high ≤ a+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have ib : i ≤ b := le_self_add.trans last
  have ai : a ≤ i := le_self_add.trans early
  obtain ⟨c,ac,ci,ic,paid⟩ := dying_call (run.until ai ib)
    ((big (by norm_num)).trans early) dying
  have late : a+434*j.s.high ≤ c := by
    refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans_lt (early.trans_lt ic)
  have cb := ci.le.trans ib
  obtain ⟨side,cut,why⟩ := h.charge_open f (by omega) (by omega) run ⟨ac,cb⟩ paid
  have keep (dir : Bool) {v w} (hv : a+41*j.s.high ≤ v) (vw : v ≤ w) (wb : w ≤ b)
      (meet : j.contact (Seventeen.baseAt j.A x k) dir v) :
      j.contact (Seventeen.baseAt j.A x k) dir w := by
    obtain ⟨n,on,site,_⟩ := beside (j:=j) (x:=x) dir (by omega : 0 < k) (by omega)
    have dv : v ∈ Set.Icc a b := ⟨le_self_add.trans hv,vw.trans wb⟩
    exact (h.lasts f on site run (h.inner dir (by omega) dv (run.live v dv)
      (by cases dir <;> simp <;> omega)) hv vw wb meet).2
  have never (v) (hv : v ∈ Set.Icc (a+41*j.s.high) c) :
      ¬j.contact (Seventeen.baseAt j.A x k) side v := fun meet => cut (keep side hv.1 hv.2 cb meet)
  have warm : a ≤ a+41*j.s.high := le_self_add
  have start : a+41*j.s.high ≤ c := (big (by norm_num)).trans late
  have part := h.cut warm start cb
  have prun := run.during warm start cb
  have open' : ∀ v ∈ Set.Icc (a+41*j.s.high) c,
      ¬j.contact (Seventeen.baseAt j.A x k) (!!side) v := fun v hv => by
    rw [Bool.not_not]; exact never v hv
  have deep := part.deep (dir:= !side) f lo hi prun open' width
    (fun n on out v hv => tied n on out v ⟨warm.trans hv.1,hv.2.trans cb⟩) (by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans late)
  have rear := (part.thick (dir:= !side) (n:=0) f lo hi prun open' (by
    rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans late) (by omega)).2 c ⟨by
      rw [add_assoc,←add_mul]
      exact (big (by norm_num)).trans late,le_rfl⟩
  rw [show walk (!side) k 0 = k by cases side <;> simp [walk]] at rear
  have hot : (j.fields.repair (j.h (Seventeen.baseAt j.A x k) c)).decaying = true := by
    rcases why with hot|thin|old
    · exact hot
    · exact absurd thin (not_le.mpr deep)
    exact (dry c ⟨ac,cb⟩ (.inl ⟨side,by cases side <;> simp [onward] <;> omega,cut⟩) old).elim
  have front : ∃ v ∈ Set.Icc c (i+267*j.s.high), j.contact (Seventeen.baseAt j.A x k) side v := by
    by_contra! none
    have cl : c ≤ i+267*j.s.high := ci.le.trans le_self_add
    have dl : i+267*j.s.high ∈ Set.Icc a b := ⟨ac.trans cl,last⟩
    have fall := marked_falls (z:=a+41*j.s.high) (u:=c) f (run.until dl.1 dl.2) warm (by
        refine le_trans ?_ late
        rw [show a+41*j.s.high+j.s.high = a+42*j.s.high by ring]
        exact big (by norm_num)) cl
      (h.inner side (by omega) dl (run.live _ dl) (by cases side <;> simp <;> omega))
      (fun v hv => by
        rcases le_total v c with q|q
        · exact never v ⟨hv.1,q⟩
        exact none v ⟨q,hv.2⟩) hot
    refine absurd fall (not_lt.mpr ?_)
    exact add_le_add ci.le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  obtain ⟨v,hv,meet⟩ := front
  intro w hw side'
  by_cases same : side' = side
  · rw [same]
    exact keep side (start.trans hv.1) (hv.2.trans hw.1) hw.2 meet
  have eq : side' = !side := by cases side' <;> cases side <;> simp_all
  rw [eq]
  exact keep (!side) start (hv.1.trans (hv.2.trans hw.1)) hw.2 rear

/-- It is not dying at i+269 dwells or later. -/
theorem Fixed.awake (h : Fixed j x r a b) (f : funded j.s) (lo : 21 < k) (hi : k+22 < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ v ∈ Set.Icc a b, frayed j x k v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).age.val))
    (width : r.R ≤ r.L+21)
    (tied : ∀ n, n+1 < j.s.Q → (n+1 < r.L ∨ r.R ≤ n) → ∀ w ∈ Set.Icc a b,
      j.contact (Seventeen.baseAt j.A x n) true w)
    (early : a+436*j.s.high ≤ i)
    (dying : (j.cell (j.A.h (Seventeen.baseAt j.A x k) i)).2.death.dying = true)
    (later : i+269*j.s.high ≤ w) (wb : w ≤ b) :
    (j.cell (j.A.h (Seventeen.baseAt j.A x k) w)).2.death.dying = false := by
  by_contra bad
  have ai : a ≤ i := le_self_add.trans early
  have first : i+267*j.s.high ≤ w :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans later
  have both := h.rescued f lo hi run dry width tied early (first.trans wb) dying
  have aw : a ≤ i+267*j.s.high := ai.trans le_self_add
  obtain ⟨c,ac,cw,wc,paid⟩ := dying_call (run.during aw first wb) (by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans later) (Bool.eq_true_of_not_eq_false bad)
  obtain ⟨side,cut,_⟩ := h.charge_open f (by omega) (by omega) run
    ⟨aw.trans ac,cw.le.trans wb⟩ paid
  exact cut (both c ⟨ac,cw.le.trans wb⟩ side)

/-- A member that is read unsettled all the time in a constant stretch is read open early in it. -/
theorem Fixed.exposed_late (h : Fixed j x r a b) (f : funded j.s) (left : 45 ≤ r.L)
    (right : r.R+45 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (dry : ∀ n < j.s.Q, ∀ v ∈ Set.Icc a b, member j.A (Seventeen.baseAt j.A x n) v →
      frayed j x n v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x n) v)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x n) v)).age.val))
    (tense : ∀ z ∈ Set.Icc (a+438*j.s.high) b, ∃ i, i < z ∧ z < i+2*j.s.high ∧
      unsettled (readAt j.fields (Seventeen.baseAt j.A x k) i))
    (tied : ∀ n, n+1 < j.s.Q → (n+1 < r.L ∨ r.R ≤ n) → ∀ w ∈ Set.Icc a b,
      j.contact (Seventeen.baseAt j.A x n) true w)
    (early : a+438*j.s.high ≤ t) (room : t+542*j.s.high ≤ b) :
    ∃ i, i < t ∧ t < i+2*j.s.high ∧ anyExposed (readAt j.fields (Seventeen.baseAt j.A x k) i) := by
  have tb : t ≤ b := le_self_add.trans room
  have big {s z : Time} (st : s ≤ z) : t+s*j.s.high ≤ t+z*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  obtain ⟨i,it,ti,open₁⟩ := tense t ⟨early,tb⟩
  refine ⟨i,it,ti,?_⟩
  by_contra shut
  have start {z i : Time} (hz : t ≤ z) (zi : z < i+2*j.s.high) : a+436*j.s.high ≤ i := by
    refine (lt_of_add_lt_add_right (a:=2*j.s.high) ?_).le
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans_lt ((early.trans hz).trans_lt zi)
  have ai := start le_rfl ti
  have wide {s z : Time} (st : s ≤ z) : a+s*j.s.high ≤ a+z*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have di : i ∈ Set.Icc a b := ⟨le_self_add.trans ai,it.le.trans tb⟩
  have links (w) (hw : w ∈ Set.Icc i b) (side : Bool) :
      j.contact (Seventeen.baseAt j.A x k) side w := by
    have m : (j.A.F (j.A.h (Seventeen.baseAt j.A x k) i)).kind = .member := run.live i di
    have inner := h.inner side (by omega) di m (by cases side <;> simp <;> omega)
    have meet : j.contact (Seventeen.baseAt j.A x k) side i := by
      by_contra cut
      exact shut ⟨side,(member_exposed _ _ m).mpr ⟨fun q => cut (read_link q),inner⟩⟩
    obtain ⟨n,on,site,_⟩ := beside (j:=j) (x:=x) side (by omega : 0 < k) (by omega)
    exact (h.lasts f on site run inner ((wide (by norm_num)).trans ai) hw.1 hw.2 meet).2
  have culprit (u) (du : u ∈ Set.Icc i b)
      (q : unsettled (readAt j.fields (Seventeen.baseAt j.A x k) u)) : ∃ side,
      (j.cell (j.A.h (near j.A (Seventeen.baseAt j.A x k) side) u)).2.death.dying = true := by
    have test := run.tests u ⟨di.1.trans du.1,du.2⟩
    have closed := linked_covered test (links u du)
    obtain ⟨⟨side,ends,more⟩,none⟩ := q.resolve_left closed
    refine ⟨side,?_⟩
    by_contra awake
    refine none ⟨side,ends,more,?_⟩
    rw [(link_port test (links u du side)).2]
    exact Bool.eq_false_of_not_eq_true awake
  have quits (side : Bool) {u w} (iu : i ≤ u) (uw : u+269*j.s.high ≤ w) (wb : w ≤ b)
      (dying : (j.cell (j.A.h (near j.A (Seventeen.baseAt j.A x k) side) u)).2.death.dying = true) :
      (j.cell (j.A.h (near j.A (Seventeen.baseAt j.A x k) side) w)).2.death.dying = false := by
    obtain ⟨n,on,site,near₁,near₂⟩ := beside (j:=j) (x:=x) side (by omega : 0 < k) (by omega)
    have m := run.live i di
    have peer := h.peer f on di site m
      (h.inner side (by omega) di m (by cases side <;> simp <;> omega)) (links i ⟨le_rfl,di.2⟩ side)
    rw [site] at dying ⊢
    exact h.awake f (by omega) (by omega) peer (fun v hv => dry n on v hv (peer.live v hv))
      (by have width := r.middle (by omega) (by omega); unfold delta at width; omega) tied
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
  obtain ⟨s₀,e₀⟩ := culprit i ⟨le_rfl,di.2⟩ open₁
  obtain ⟨s₁,e₁⟩ := culprit u₁ ⟨i₁,b₁⟩ q₁
  obtain ⟨s₂,e₂⟩ := culprit u₂ ⟨i₁.trans i₂,b₂⟩ q₂
  have n₁ : s₁ ≠ s₀ := by
    rintro rfl
    exact Bool.noConfusion ((quits s₁ le_rfl far₁ b₁ e₀).symm.trans e₁)
  have n₂ : s₂ ≠ s₀ := by
    rintro rfl
    exact Bool.noConfusion ((quits s₂ le_rfl (far₁.trans i₂) b₂ e₀).symm.trans e₂)
  have n₃ : s₂ ≠ s₁ := by
    rintro rfl
    exact Bool.noConfusion ((quits s₂ i₁ far₂ b₂ e₁).symm.trans e₂)
  cases s₀ <;> cases s₁ <;> cases s₂ <;> simp_all
end
end Gacs.Paper.Frontier.Stage.Support
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.exposed_late
