module

public import Mine.TracesTally
public import Mine.TracesDoom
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

/-! The facts about a constant stretch with 22 pitches between the opening and each end in place of 45.
A member of the opening and its neighbours still have 21 others on each side. Ported from `Mine/TracesQuiet`,
`Mine/TracesAwake`, `Mine/TracesWorn` and `Mine/TracesDoom`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {r : Rims j.s} {a b c g i t u v w z : Time}
  {k m n : ℕ}

/-- A member open on one side has 21 linked members on the other. -/
theorem Fixed.bay_thick {dir : Bool} (h : Fixed j x r a b) (f : funded j.s) (lo : 20 < k)
    (hi : k+21 < j.s.Q) (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) (!dir) w)
    (long : a+349*j.s.high ≤ b) (small : n ≤ 20) :
    MemberRun j.A (Seventeen.baseAt j.A x (walk dir k (n+1))) a b ∧
      ∀ w ∈ Set.Icc (a+349*j.s.high) b, j.contact (Seventeen.baseAt j.A x (walk dir k n)) dir w := by
  cases dir
  · simp only [walk,Bool.false_eq_true,ite_false]
    induction n with
    | zero =>
      obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
      exact h.stem_step (n:=0) f (by omega) run gap long small run
    | succ n ih =>
      obtain ⟨i,rfl⟩ : ∃ i, k = i+1+(n+1) := ⟨k-(n+1)-1,by omega⟩
      have := (ih (by omega)).1
      rw [show i+1+(n+1)-(n+1) = i+1 by omega] at this ⊢
      rw [show i+1+(n+1)-(n+1+1) = i by omega]
      exact h.stem_step f (by omega) run gap long small this
  simp only [walk,ite_true]
  exact h.rooted f (by omega) run gap long (by omega) small

/-- Every member of the band is linked to the exterior within 21 steps on one side. -/
theorem Fixed.bay_reach (h : Fixed j x r a b) (f : funded j.s) (left : 22 ≤ r.L)
    (right : r.R+22 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (early : a+390*j.s.high ≤ w) (wb : w ≤ b)
    (live : member j.A (Seventeen.baseAt j.A x k) w) :
    ∃ dir, ∃ n ≤ 21, (walk dir k n < r.L ∨ r.R ≤ walk dir k n) ∧ walk dir k n < j.s.Q ∧
      ∀ i < n, j.contact (Seventeen.baseAt j.A x (walk dir k i)) dir w := by
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have aw : a ≤ w := le_self_add.trans early
  have dw : w ∈ Set.Icc a b := ⟨aw,wb⟩
  have warm : a+41*j.s.high ≤ w :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans early
  by_cases all : ∀ i < k+1-r.L, j.contact (Seventeen.baseAt j.A x (k-i)) false w
  · refine ⟨false,k+1-r.L,by omega,?_,?_,?_⟩ <;>
      simp only [walk,Bool.false_eq_true,ite_false]
    · omega
    · omega
    exact all
  push Not at all
  obtain ⟨i,⟨hi,cut⟩,least⟩ : ∃ i, (i < k+1-r.L ∧
      ¬j.contact (Seventeen.baseAt j.A x (k-i)) false w) ∧
      ∀ m < i, ¬(m < k+1-r.L ∧ ¬j.contact (Seventeen.baseAt j.A x (k-m)) false w) :=
    ⟨Nat.find all,Nat.find_spec all,fun m hm => Nat.find_min all hm⟩
  have peers (m : ℕ) (hm : m ≤ i) : member j.A (Seventeen.baseAt j.A x (k-m)) w := by
    induction m with
    | zero => exact live
    | succ m ih =>
      have was := ih (by omega)
      have meet : j.contact (Seventeen.baseAt j.A x (k-m)) false w := by
        by_contra no
        exact least m (by omega) ⟨by omega,no⟩
      refine (h.peer f (by omega) dw ?_ was
        (h.inner false (by omega) dw was (by simp; omega)) meet).live w dw
      rw [show k-m = k-(m+1)+1 by omega,prior_site]
  have me := peers i le_rfl
  have on : k-i < j.s.Q := by omega
  have base : a ≤ a+41*j.s.high := le_self_add
  have small := h.cut base warm wb
  have run := small.run on ⟨warm,le_rfl⟩ me
  have gap : ∀ z ∈ Set.Icc (a+41*j.s.high) w,
      ¬j.contact (Seventeen.baseAt j.A x (k-i)) (!true) z := fun z hz meet => by
    have site : near j.A (Seventeen.baseAt j.A x (k-i)) false = Seventeen.baseAt j.A x (k-i-1) := by
      rw [show k-i = k-i-1+1 by omega,prior_site]; rfl
    have full := h.run on dw me
    have dz : z ∈ Set.Icc a b := ⟨base.trans hz.1,hz.2.trans wb⟩
    exact cut (h.lasts (dir:=false) f (by omega) site full
      (h.inner false on dz (full.live z dz) (by simp; omega)) hz.1 hz.2 wb meet).2
  have long : a+41*j.s.high+349*j.s.high ≤ w := by
    rw [add_assoc,←add_mul]
    exact le_trans (le_of_eq (by norm_num)) early
  refine ⟨true,r.R-k,by omega,?_,?_,?_⟩ <;> simp only [walk,ite_true]
  · omega
  · omega
  intro m hm
  have := (small.bay_thick (dir:=true) (k:=k-i) (n:=i+m) f (by omega) (by omega) run gap long
    (by omega)).2 w ⟨long,le_rfl⟩
  simp only [walk,ite_true] at this
  rwa [show k-i+(i+m) = k+m by omega] at this

/-- Links between members of the stretch give the stored depth after 44 dwells. The 22nd member of
the row is an end of the colony or has a linked member of the outside behind it, so it does not
announce its own death. -/
theorem Fixed.bay_deep {dir : Bool} (h : Fixed j x r a b) (f : funded j.s) (lo : 20 < k)
    (hi : k+21 < j.s.Q) (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) (!dir) w)
    (width : r.R ≤ r.L+21)
    (tied : ∀ n, n+1 < j.s.Q → (n+1 < r.L ∨ r.R ≤ n) → ∀ w ∈ Set.Icc a b,
      j.contact (Seventeen.baseAt j.A x n) true w)
    (long : a+393*j.s.high ≤ b) :
    delta < ((j.portal.repair (j.h (Seventeen.baseAt j.A x k) b)).depth dir).val := by
  have first : a+349*j.s.high ≤ b :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  have thick (n) (hn : n ≤ 20) := h.bay_thick (dir:=dir) (n:=n) f lo hi run gap first hn
  have start : walk dir k 0 = k := by cases dir <;> simp [walk]
  have inside (n) (hn : n ≤ 21) : walk dir k n < j.s.Q := by
    cases dir <;> simp [walk] <;> omega
  have back (m : ℕ) (on : m+1 < j.s.Q) (out : m+1 < r.L ∨ r.R ≤ m) (w) (hw : w ∈ Set.Icc a b) :
      j.contact (Seventeen.baseAt j.A x (m+1)) false w := by
    have q := tied m on out w hw
    unfold contact at q ⊢
    rw [forward_site] at q
    rw [prior_site]
    exact Thirteen.swap _ _ true q
  have place : if dir then r.R ≤ k+21 else k < r.L+21 := by
    have ha : a ∈ Set.Icc a b := ⟨le_rfl,h.order⟩
    cases dir
    · simp only [Bool.false_eq_true,ite_false]
      by_contra far
      exact gap a ha (tied k (by omega) (.inr (by omega)) a ha)
    simp only [ite_true]
    by_contra far
    obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    exact gap a ha (back m (by omega) (.inl (by omega)) a ha)
  have runs (n) (hn : n ≤ 21) : MemberRun j.A (Seventeen.baseAt j.A x (walk dir k n)) a b := by
    cases n with
    | zero => rw [start]; exact run
    | succ n => exact (thick n (by omega)).1
  have firm (n) (hn : n ≤ 20) (u) (hu : u ∈ Set.Icc (a+349*j.s.high) b) :
      member j.A (Seventeen.baseAt j.A x (walk dir k (n+1))) u ∧
        guard j.A.M j.A.h (Seventeen.baseAt j.A x (walk dir k (n+1))) u true ∧
        braced (neighborsAt j.A (Seventeen.baseAt j.A x (walk dir k (n+1))) u) := by
    have date : u ∈ Set.Icc a b := ⟨le_self_add.trans hu.1,hu.2⟩
    have live := (runs (n+1) (by omega)).live u date
    have test := (runs (n+1) (by omega)).tests u date
    refine ⟨live,test,braced_of_links j.ground test ?_⟩
    intro side
    by_cases way : side = dir
    · rw [way]
      rcases Nat.lt_or_ge n 20 with q|q
      · refine .inl ⟨(thick (n+1) (by omega)).2 u hu,?_⟩
        rw [walk_near dir (by omega)]
        exact (runs (n+2) (by omega)).live u date
      have n20 : n = 20 := by omega
      subst n20
      by_cases more : if dir then k+22 < j.s.Q else 22 ≤ k
      · have on : walk dir k 22 < j.s.Q := by
          cases dir <;> simp [walk] at more ⊢ <;> omega
        have out : walk dir k 22 < r.L ∨ r.R ≤ walk dir k 22 := by
          cases dir <;> simp only [walk,Bool.false_eq_true,ite_false,ite_true] at place more ⊢ <;> omega
        refine .inl ⟨?_,?_⟩
        · cases dir
          · simp only [walk,Bool.false_eq_true,ite_false] at place more ⊢
            rw [show k-21 = k-22+1 by omega]
            exact back (k-22) (by omega) (.inl (by omega)) u date
          simp only [walk,ite_true] at place more ⊢
          exact tied (k+21) (by omega) (.inr place) u date
        have eq : near j.A (Seventeen.baseAt j.A x (walk dir k 21)) dir =
            Seventeen.baseAt j.A x (walk dir k 22) := by
          cases dir
          · simp only [walk,Bool.false_eq_true,ite_false] at more ⊢
            rw [show k-21 = k-22+1 by omega,prior_site]
          simp only [walk,ite_true]
          rw [forward_site]
        rw [eq]
        exact (h.run on ⟨le_rfl,h.order⟩ (h.outside _ on out)).live u date
      · right
        have on := inside 21 le_rfl
        have addr := h.stay.aligned _ on u date.1 date.2 live
        unfold endCell index
        change (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k 21)) u)).addr.val % (j.s.Q:ℤ) = _
        have small : ((walk dir k 21:ℕ):ℤ) % (j.s.Q:ℤ) = (walk dir k 21:ℕ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast on)
        rw [addr,small]
        cases dir
        · simp only [Bool.false_eq_true,ite_false,not_le] at more
          change ((walk false k 21:ℕ):ℤ) = 0
          simp only [walk,Bool.false_eq_true,ite_false]
          omega
        simp only [ite_true,not_lt] at more
        change ((walk true k 21:ℕ):ℤ) = (j.s.Q:ℤ)-1
        simp only [walk,ite_true]
        omega
    have way' : side = !dir := by cases side <;> cases dir <;> simp_all
    rw [way']
    have eq := walk_near (j:=j) (x:=x) (k:=k) (n:=n) dir (by omega)
    have site : near j.A (Seventeen.baseAt j.A x (walk dir k (n+1))) (!dir) =
        Seventeen.baseAt j.A x (walk dir k n) := by
      have z := Gap15.back_site j.A (Seventeen.baseAt j.A x (walk dir k n)) dir
      rw [eq] at z
      exact z
    refine .inl ⟨?_,by rw [site]; exact (runs n (by omega)).live u date⟩
    have link := (thick n hn).2 u hu
    unfold contact at link
    rw [eq] at link
    unfold Gap15.neighborsAt
    rw [site]
    exact Thirteen.swap _ _ _ link
  have mid : a+349*j.s.high ≤ a+349*j.s.high+2*j.s.high := le_self_add
  have ready : a+349*j.s.high+2*j.s.high+42*j.s.high ≤ b := by
    refine le_trans (le_of_eq ?_) long
    ring
  have back' : Backing j.portal j.h (Seventeen.baseAt j.A x k) dir (a+349*j.s.high+2*j.s.high) b := by
    refine ⟨fun n => Seventeen.baseAt j.A x (walk dir k n),by simp only [start],?_⟩
    intro n short
    unfold delta at short
    have part := (runs n (by omega)).during (le_self_add.trans mid) (le_self_add.trans ready) le_rfl
    refine ⟨part.run,fun u l w => ?_⟩
    have hu : u ∈ Set.Icc (a+349*j.s.high) b := ⟨mid.trans l,w⟩
    have date : u ∈ Set.Icc a b := ⟨le_self_add.trans hu.1,w⟩
    have link := (thick n (by omega)).2 u hu
    obtain ⟨pair,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
      ((runs n (by omega)).tests u date) link
    rw [walk_near dir (by omega)] at read
    have calm := awake_of_braced (actualLives j) j.ground
      (fun c lo' hi' => firm n (by omega) c ⟨lo',hi'.trans w⟩) l le_rfl
    refine ⟨lends_of_awake (A:=j.A) (fun _ => rfl) ⟨pair,?_⟩ read calm,read⟩
    have := inside n (by omega)
    exact h.inner dir (by omega) date ((runs n (by omega)).live u date) (by
      cases dir <;> simp [walk] at this ⊢ <;> omega)
  exact back'.deep j.writesFace ready le_rfl

/-- After 699 dwells with constant membership a member that is not doomed beyond age U-2Q is lost only if
its mark timer had nearly run out. It was open on one side since 41 dwells after the start. -/
theorem Fixed.bay_loss (h : Fixed j x r a b) (f : funded j.s) (left : 22 ≤ r.L)
    (right : r.R+22 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (dry : ∀ v ∈ Set.Icc a b, frayed j x k v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).age.val))
    (early : a+432*j.s.high ≤ u) (eq : u+267*j.s.high = b)
    (live : member j.A (Seventeen.baseAt j.A x k) b)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A x k) b w)
    (lost : ¬member j.A (Seventeen.baseAt j.A x k) w)
    (tied : ∀ n, n+1 < j.s.Q → (n+1 < r.L ∨ r.R ≤ n) → ∀ w ∈ Set.Icc a b,
      j.contact (Seventeen.baseAt j.A x n) true w) :
    (j.fields.delay (j.h (Seventeen.baseAt j.A x k) (u+j.s.high))).val < 100000 ∧
      ∃ side, ∀ v ∈ Set.Icc (a+41*j.s.high) b, ¬j.contact (Seventeen.baseAt j.A x k) side v := by
  have ub : u ≤ b := eq ▸ le_self_add
  have au : a ≤ u := le_self_add.trans early
  have ab := au.trans ub
  have on : k < j.s.Q := by omega
  have here : b ∈ Set.Icc a b := ⟨ab,le_rfl⟩
  have run := h.run on here live
  have big {s t : Time} (st : s ≤ t) : a+s*j.s.high ≤ a+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have inner (dir : Bool) {v} (hv : v ∈ Set.Icc a b) :=
    h.inner dir on hv (run.live v hv) (by cases dir <;> simp <;> omega)
  have peer (dir : Bool) : ∃ m < j.s.Q, near j.A (Seventeen.baseAt j.A x k) dir =
      Seventeen.baseAt j.A x m := by
    cases dir
    · exact ⟨k-1,by omega,by
        obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        rw [prior_site]; rfl⟩
    exact ⟨k+1,by omega,forward_site j.A x k⟩
  have never (dir : Bool) (cut : ¬j.contact (Seventeen.baseAt j.A x k) dir b) (v)
      (hv : v ∈ Set.Icc (a+41*j.s.high) b) : ¬j.contact (Seventeen.baseAt j.A x k) dir v :=
    fun meet => by
      obtain ⟨m,om,site⟩ := peer dir
      exact cut (h.lasts f om site run (inner dir ⟨le_self_add.trans hv.1,hv.2⟩)
        hv.1 hv.2 le_rfl meet).2
  rcases loss_cause f (run.during au ub le_rfl) le_rfl eq
      (fun v hv => dry v ⟨au.trans hv.1,hv.2⟩ (h.frayed_back f on live act lost (dry b here) v
        ⟨((big (by norm_num)).trans early).trans hv.1,hv.2⟩)) act lost with
    ⟨side,blocked,thin⟩|⟨side,_,_,cut,why⟩
  · exfalso
    have cut : ¬j.contact (Seventeen.baseAt j.A x k) side b := fun meet => by
      obtain ⟨m,om,site⟩ := peer side
      have mate := (h.peer f om here site live (inner side here) meet).live b here
      obtain ⟨pair,read⟩ := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
        (run.tests b here) meet
      refine blocked ⟨⟨pair.1,pair.2⟩,fun _ => ?_⟩
      rw [site] at read
      exact (congrArg (fun z : Repair j.s => z.kind) read).trans mate
    have warm : a ≤ a+41*j.s.high := le_self_add
    have last : a+41*j.s.high ≤ b := (big (by norm_num)).trans (early.trans ub)
    have deep := (h.cut warm last le_rfl).bay_deep (dir:= !side) f (by omega) (by omega)
      (run.during warm last le_rfl)
      (fun v hv => by rw [Bool.not_not]; exact never side cut v hv)
      (by have width := r.middle (by omega) (by omega); unfold delta at width; omega)
      (fun n on out v hv => tied n on out v ⟨warm.trans hv.1,hv.2⟩) (by
        rw [←eq]
        refine le_trans ?_ (add_le_add_left early _)
        rw [add_assoc,←add_mul,add_assoc,←add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    exact absurd thin (not_le.mpr deep)
  rcases why with ⟨v,hv,meet⟩|timer|load
  · exact (never side cut v ⟨(big (by norm_num)).trans (early.trans hv.1),hv.2⟩ meet).elim
  · exact ⟨timer,side,never side cut⟩
  obtain ⟨v,hv,full⟩ := load
  refine (open_light f run le_self_add (inner side here) (never side cut) ?_ ?_ hv.2 full).elim
  · rw [add_assoc,←add_mul]
    exact (big (by norm_num)).trans (early.trans ub)
  refine le_trans ?_ hv.1
  exact add_le_add_left ((big (by norm_num)).trans early) _

/-- A member dying at i is linked on both sides from i+267 dwells on. -/
theorem Fixed.bay_rescued (h : Fixed j x r a b) (f : funded j.s) (lo : 20 < k) (hi : k+21 < j.s.Q)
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
  have deep := part.bay_deep (dir:= !side) f lo hi prun open' width
    (fun n on out v hv => tied n on out v ⟨warm.trans hv.1,hv.2.trans cb⟩) (by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans late)
  have rear := (part.bay_thick (dir:= !side) (n:=0) f lo hi prun open' (by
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
theorem Fixed.bay_awake (h : Fixed j x r a b) (f : funded j.s) (lo : 20 < k) (hi : k+21 < j.s.Q)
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
  have both := h.bay_rescued f lo hi run dry width tied early (first.trans wb) dying
  have aw : a ≤ i+267*j.s.high := ai.trans le_self_add
  obtain ⟨c,ac,cw,wc,paid⟩ := dying_call (run.during aw first wb) (by
    rw [add_assoc,←add_mul]
    exact (le_of_eq (by norm_num)).trans later) (Bool.eq_true_of_not_eq_false bad)
  obtain ⟨side,cut,_⟩ := h.charge_open f (by omega) (by omega) run
    ⟨aw.trans ac,cw.le.trans wb⟩ paid
  exact cut (both c ⟨ac,cw.le.trans wb⟩ side)

/-- A member that is read unsettled all the time in a constant stretch is read open early in it. -/
theorem Fixed.bay_exposed_late (h : Fixed j x r a b) (f : funded j.s) (left : 22 ≤ r.L)
    (right : r.R+22 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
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
    exact h.bay_awake f (by omega) (by omega) peer (fun v hv => dry n on v hv (peer.live v hv))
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

/-- A band member read open late in a constant stretch was open on that side all along. -/
theorem Fixed.bay_side (h : Fixed j x r a b) (f : funded j.s) (left : 22 ≤ r.L)
    (right : r.R+22 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b) (date : i ∈ Set.Icc a b)
    (ex : anyExposed (readAt j.fields (Seventeen.baseAt j.A x k) i)) :
    ∃ side, ∀ v ∈ Set.Icc (a+41*j.s.high) i, ¬j.contact (Seventeen.baseAt j.A x k) side v := by
  obtain ⟨side,ex⟩ := ex
  have m : (j.A.F (j.A.h (Seventeen.baseAt j.A x k) i)).kind = .member := run.live i date
  have bare := ((member_exposed _ _ m).mp ex).1
  refine ⟨side,fun v hv meet => ?_⟩
  have dv : v ∈ Set.Icc a b := ⟨le_self_add.trans hv.1,hv.2.trans date.2⟩
  have inner := h.inner side (by omega) dv (run.live v dv) (by cases side <;> simp <;> omega)
  have peer : ∃ m < j.s.Q, near j.A (Seventeen.baseAt j.A x k) side = Seventeen.baseAt j.A x m := by
    cases side
    · exact ⟨k-1,by omega,by
        obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
        rw [prior_site]; rfl⟩
    exact ⟨k+1,by omega,forward_site j.A x k⟩
  obtain ⟨n,on,site⟩ := peer
  have now := (h.lasts f on site run inner hv.1 hv.2 date.2 meet).2
  have adj₀ := observesSide (j:=side) j.issuer (j.ground.regular.legal i) (run.tests i date)
    (j.ground.letters _ now.1).1 (j.ground.letters _ now.2.1) (p.fits_ink j.n now.2.2.2.1)
  have addr : (Gap15.Fields.nearby (A:=j.A) (Seventeen.baseAt j.A x k) i).adjacent side = true := by
    change (ports j.M.L (Gap15.Fields.nearby (A:=j.A) (Seventeen.baseAt j.A x k) i)).adjacent side =
      true at adj₀
    simp only [ports] at adj₀
    split at adj₀
    · exact adj₀
    contradiction
  refine bare ⟨addr,?_⟩
  change siblings (j.fields.repair (j.A.h (Seventeen.baseAt j.A x k) i)).toActor.toCell
    (j.fields.repair ((Gap15.Fields.nearby (A:=j.A) (Seventeen.baseAt j.A x k) i).side side)).toActor.toCell
      side
  rw [j.fields.actor,j.fields.actor,Gap15.contactSite (A:=j.A) addr]
  exact now

/-- No band member is at age U-2Q, next to an outside that is younger than U-4Q. -/
theorem Fixed.bay_off_mid (h : Fixed j x r a b) (f : funded j.s) (size : 1000 ≤ j.s.Q) (left : 22 ≤ r.L)
    (right : r.R+22 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (still : Gacs.Paper.Frontier.Shift.back = 0) (early : a+390*j.s.high ≤ w) (wb : w ≤ b)
    (young : ∀ m < j.s.Q, (m < r.L ∨ r.R ≤ m) →
      (j.A.F (j.A.h (Seventeen.baseAt j.A x m) w)).age.on+4*j.s.Q < j.s.U)
    (live : member j.A (Seventeen.baseAt j.A x k) w) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A x k) w)).age.val ≠ j.s.U-2*j.s.Q := by
  simp only [on_still still] at young
  intro bad
  obtain ⟨dir,n,hn,out,on,links⟩ := h.bay_reach f left right lk kr early wb live
  have start : walk dir k 0 = k := by cases dir <;> simp [walk]
  have go := clock_mid (j:=j) (dir:=dir) (n:=n)
    (f:=fun i => j.occupant (Seventeen.baseAt j.A x (walk dir k i)) w) size hn
    (fun i hi => by
      have := links i hi
      unfold contact at this
      rw [walk_near dir (by omega)] at this
      exact this)
    (by rw [start]; exact bad)
  have cap := young _ on out
  change (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k n)) w)).age.val ≤ _ ∧
    _ ≤ (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k n)) w)).age.val+n at go
  omega

/-- A band member above age U-2Q puts one of the two lips at age 21 or less. -/
theorem Fixed.bay_old_lip (h : Fixed j x r a b) (f : funded j.s) (size : 1000 ≤ j.s.Q) (left : 22 ≤ r.L)
    (right : r.R+22 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (still : Gacs.Paper.Frontier.Shift.back = 0) (early : a+390*j.s.high ≤ w) (wb : w ≤ b)
    (young : ∀ m < j.s.Q, (m < r.L ∨ r.R ≤ m) →
      (j.A.F (j.A.h (Seventeen.baseAt j.A x m) w)).age.on+4*j.s.Q < j.s.U)
    (live : member j.A (Seventeen.baseAt j.A x k) w)
    (old : j.s.U-2*j.s.Q < (j.A.F (j.A.h (Seventeen.baseAt j.A x k) w)).age.val) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A x (r.L-1)) w)).age.on ≤ 21 ∨
      (j.A.F (j.A.h (Seventeen.baseAt j.A x r.R) w)).age.on ≤ 21 := by
  simp only [on_still still] at young ⊢
  obtain ⟨dir,n,hn,out,on,links⟩ := h.bay_reach f left right lk kr early wb live
  have ex : ∃ n, walk dir k n < r.L ∨ r.R ≤ walk dir k n := ⟨n,out⟩
  obtain ⟨N,hN,least⟩ : ∃ N, (walk dir k N < r.L ∨ r.R ≤ walk dir k N) ∧
      ∀ m < N, ¬(walk dir k m < r.L ∨ r.R ≤ walk dir k m) :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩
  have Nn : N ≤ n := by
    by_contra! lt
    exact least n lt out
  have start : walk dir k 0 = k := by cases dir <;> simp [walk]
  have pos : 1 ≤ N := by
    by_contra! no
    obtain rfl : N = 0 := by omega
    rw [start] at hN
    omega
  have lip : walk dir k N = r.L-1 ∨ walk dir k N = r.R := by
    have := least (N-1) (by omega)
    cases dir
    · simp only [walk,Bool.false_eq_true,ite_false] at this hN ⊢; omega
    simp only [walk,ite_true] at this hN ⊢; omega
  have go := clock_walk (j:=j) (dir:=dir) (n:=N)
    (f:=fun i => j.occupant (Seventeen.baseAt j.A x (walk dir k i)) w) size
    (fun i hi => by
      have := links i (by omega)
      unfold contact at this
      rw [walk_near dir (by omega)] at this
      exact this)
    (by
      rw [start]
      change j.s.U < (j.A.F (j.A.h (Seventeen.baseAt j.A x k) w)).age.val+2*j.s.Q
      omega)
  have inside : walk dir k N < j.s.Q := by
    rcases lip with e|e
    · rw [e]; omega
    rw [e]; omega
  have cap := young _ inside hN
  change j.s.U < (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k N)) w)).age.val+2*j.s.Q+N ∨
    (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k N)) w)).age.val ≤ N at go
  rcases lip with e|e
  · rw [e] at go cap
    left; omega
  rw [e] at go cap
  right; omega
end
end Gacs.Paper.Frontier.Stage.Support
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.bay_loss
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.bay_exposed_late
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.bay_old_lip
