module

public import Mine.TracesCause
public import Mine.TracesSeed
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

/-! A loss in a band whose set of members did not change for 660 dwells before the fatal read. The
member that is lost is thick behind and has a middle age, both by its links, so only two causes are left:
a mark timer that had nearly run out, or a load of 43. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {a b c g t u v w : Time}
  {i k m n : ℕ}

theorem Fixed.cut (h : Fixed j x r a b) (ac : a ≤ c) (cg : c ≤ g) (gb : g ≤ b) :
    Fixed j x r c g := by
  refine ⟨cg,fun k on => (h.safe k on).narrow ac gb,
    ⟨fun i on z lo hi live z' lo' hi' => h.stay.stays i on z (ac.trans lo) (hi.trans gb) live z' lo'
      (hi'.trans gb),fun i on z lo hi live => h.stay.aligned i on z (ac.trans lo) (hi.trans gb) live⟩,
    fun k on out => (h.run on ⟨le_rfl,h.order⟩ (h.outside k on out)).live c ⟨ac,cg.trans gb⟩,
    fun k on z hz live => (h.run on ⟨ac.trans hz.1,hz.2.trans gb⟩ live).live c ⟨ac,cg.trans gb⟩,
    fun n lo hi z z₀ z₁ => h.age n lo hi z (ac.trans z₀) (z₁.trans gb)⟩

/-- A contact between two members of the stretch lasts to its end. -/
theorem Fixed.lasts {dir : Bool} (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q) {y : ℤ}
    (eq : near j.A y dir = Seventeen.baseAt j.A x k) (run : MemberRun j.A y a b)
    (inner : ¬endCell dir (j.A.F (j.A.h y u)).toHead)
    (early : a+41*j.s.high ≤ u) (ut : u ≤ t) (tb : t ≤ b) (meet : j.contact y dir u) :
    MemberRun j.A (Seventeen.baseAt j.A x k) a b ∧ j.contact y dir t := by
  have date : u ∈ Set.Icc a b := ⟨le_self_add.trans early,ut.trans tb⟩
  have peer := h.peer f on date eq (run.live u date) inner meet
  have at₀ := date.1.trans ut
  refine ⟨peer,Lasting.permanent f (run.during le_rfl at₀ tb) ?_ early ut meet⟩
  rw [eq]
  exact peer.during le_rfl at₀ tb

/-- The mirror of root_step: one more link to the left behind a member open on its right. -/
theorem Fixed.stem_step (h : Fixed j x r a b) (f : funded j.s) (right : i+1+n+1 < j.s.Q)
    (run : MemberRun j.A (Seventeen.baseAt j.A x (i+1+n)) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x (i+1+n)) true w)
    (long : a+349*j.A.M.P.upper ≤ b) (small : n ≤ 20)
    (last : MemberRun j.A (Seventeen.baseAt j.A x (i+1)) a b) :
    MemberRun j.A (Seventeen.baseAt j.A x i) a b ∧
      ∀ w ∈ Set.Icc (a+349*j.A.M.P.upper) b, j.contact (Seventeen.baseAt j.A x (i+1)) false w := by
  have total : a+41*j.A.M.P.upper+308*j.A.M.P.upper = a+349*j.A.M.P.upper := by ring
  have aa : a ≤ a+41*j.A.M.P.upper := le_self_add
  have mid : a+41*j.A.M.P.upper ≤ a+349*j.A.M.P.upper := total ▸ le_self_add
  have whole (z) (hz : z ∈ Set.Icc (a+41*j.A.M.P.upper) (a+349*j.A.M.P.upper)) : z ∈ Set.Icc a b :=
    ⟨aa.trans hz.1,hz.2.trans long⟩
  by_cases ever : ∃ w ∈ Set.Icc (a+41*j.A.M.P.upper) (a+349*j.A.M.P.upper),
      j.contact (Seventeen.baseAt j.A x (i+1)) false w
  · obtain ⟨w,hw,meet⟩ := ever
    have inner := h.inner false (by omega) (whole w hw) (last.live w (whole w hw)) (by simp)
    exact ⟨(h.lasts f (by omega) (prior_site j.A x i) last inner hw.1 hw.2 long meet).1,
      fun z hz => (h.lasts f (by omega) (prior_site j.A x i) last inner hw.1 (hw.2.trans hz.1) hz.2
        meet).2⟩
  push Not at ever
  exfalso
  have dead := island_recent (A:=j.A) (x:=Seventeen.baseAt j.A x (i+1+n)) (j:=false) (n:=n)
    (a:=a+41*j.A.M.P.upper) (t:=a+349*j.A.M.P.upper) (actualPurge j) j.ground (actualStrict j).watch
    (by unfold delta; omega)
    (run.during (aa.trans le_self_add) (by
      rw [add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) long).run
    (fun m hm z lo hi => by
      rw [show i+1+n = i+1+n-m+m by omega,stepTo_back]
      exact inspect (h.safe (i+1+n-m) (by omega)) (aa.trans (le_self_add.trans lo)) (hi.trans long))
    (fun z lo hi => by
      rw [stepTo_back]
      exact ever z ⟨lo,hi⟩)
    (fun z lo hi => gap z (whole z ⟨lo,hi⟩))
    (fun z lo hi => h.inner true (by omega) (whole z ⟨lo,hi⟩)
      (run.live z (whole z ⟨lo,hi⟩)) (by simpa using right))
    (fun z lo hi => run.live z (whole z ⟨lo,hi⟩))
  rw [total] at dead
  exact lt_irrefl _ dead

/-- The pitch n steps from k, to the right for true and to the left for false. -/
def walk (dir : Bool) (k n : ℕ) : ℕ := if dir then k+n else k-n

theorem walk_near (dir : Bool) (room : n < k) :
    near j.A (Seventeen.baseAt j.A x (walk dir k n)) dir = Seventeen.baseAt j.A x (walk dir k (n+1)) := by
  cases dir
  · simp only [walk,Bool.false_eq_true,ite_false]
    rw [show k-n = k-(n+1)+1 by omega,prior_site]
  simp only [walk,ite_true]
  rw [forward_site,Nat.add_assoc]

/-- A member open on one side has 21 linked members on the other. -/
theorem Fixed.thick {dir : Bool} (h : Fixed j x r a b) (f : funded j.s) (lo : 21 < k)
    (hi : k+22 < j.s.Q) (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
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
theorem Fixed.reach (h : Fixed j x r a b) (f : funded j.s) (left : 45 ≤ r.L)
    (right : r.R+45 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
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
  have := (small.thick (dir:=true) (k:=k-i) (n:=i+m) f (by omega) (by omega) run gap long
    (by omega)).2 w ⟨long,le_rfl⟩
  simp only [walk,ite_true] at this
  rwa [show k-i+(i+m) = k+m by omega] at this

/-- Along links a high clock stays high, or has wrapped to a small one. -/
theorem clock_walk {f : ℕ → Cell j.s} {dir : Bool} (size : 1000 ≤ j.s.Q)
    (links : ∀ i < n, siblings (f i) (f (i+1)) dir)
    (old : j.s.U < (f 0).age.val+2*j.s.Q) :
    j.s.U < (f n).age.val+2*j.s.Q+n ∨ (f n).age.val ≤ n := by
  induction n with
  | zero => exact .inl old
  | succ n ih =>
    have near₀ := (links n (by omega)).2.2.1
    have before := ih (fun i hi => links i (by omega))
    have cells : common (f n) (f (n+1)) ∨ straddle (f n) (f (n+1)) :=
      near₀.elim (fun h => .inl h.1) (fun h => .inr h.crossing)
    rcases cells with same|⟨_,c⟩|⟨_,c⟩
    · rcases same with ⟨_,l⟩|⟨_,l⟩ <;> (have := l.1; have := l.2; omega)
    · have := c.1; have := c.2
      omega
    have := c.1; have := c.2
    omega

/-- A band member has a middle age, unless an exterior clock within 21 pitches of it reads at most 21. -/
theorem Fixed.middle (h : Fixed j x r a b) (f : funded j.s) (size : 1000 ≤ j.s.Q) (left : 45 ≤ r.L)
    (right : r.R+45 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
    (still : Gacs.Paper.Frontier.Shift.back = 0) (early : a+390*j.s.high ≤ w) (wb : w ≤ b)
    (young : ∀ m < j.s.Q, (m < r.L ∨ r.R ≤ m) →
      (j.A.F (j.A.h (Seventeen.baseAt j.A x m) w)).age.on+4*j.s.Q < j.s.U)
    (live : member j.A (Seventeen.baseAt j.A x k) w) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A x k) w)).age.val+2*j.s.Q ≤ j.s.U ∨
      ∃ m < j.s.Q, (m < r.L ∨ r.R ≤ m) ∧ m ≤ k+21 ∧ k ≤ m+21 ∧
        (j.A.F (j.A.h (Seventeen.baseAt j.A x m) w)).age.val ≤ 21 := by
  simp only [on_still still] at young
  by_contra! bad
  obtain ⟨old,none⟩ := bad
  obtain ⟨dir,n,hn,out,on,links⟩ := h.reach f left right lk kr early wb live
  have start : walk dir k 0 = k := by cases dir <;> simp [walk]
  have go := clock_walk (j:=j) (dir:=dir) (n:=n)
    (f:=fun i => j.occupant (Seventeen.baseAt j.A x (walk dir k i)) w) size
    (fun i hi => by
      have := links i hi
      unfold contact at this
      rw [walk_near dir (by omega)] at this
      exact this)
    (by rw [start]; exact old)
  have cap := young _ on out
  have low := none _ on out (by cases dir <;> simp [walk] <;> omega)
    (by cases dir <;> simp [walk] <;> omega)
  change j.s.U < (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k n)) w)).age.val+2*j.s.Q+n ∨
    (j.A.F (j.A.h (Seventeen.baseAt j.A x (walk dir k n)) w)).age.val ≤ n at go
  omega

/-- Links between members of the stretch give the stored depth after 44 dwells. The band is at most
21 wide and the pitches outside it are linked, so the 22nd member of the row has a linked member
behind it and does not announce its own death. -/
theorem Fixed.deep {dir : Bool} (h : Fixed j x r a b) (f : funded j.s) (lo : 21 < k)
    (hi : k+22 < j.s.Q) (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b)
    (gap : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x k) (!dir) w)
    (width : r.R ≤ r.L+21)
    (tied : ∀ n, n+1 < j.s.Q → (n+1 < r.L ∨ r.R ≤ n) → ∀ w ∈ Set.Icc a b,
      j.contact (Seventeen.baseAt j.A x n) true w)
    (long : a+393*j.s.high ≤ b) :
    delta < ((j.portal.repair (j.h (Seventeen.baseAt j.A x k) b)).depth dir).val := by
  have first : a+349*j.s.high ≤ b :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  have thick (n) (hn : n ≤ 20) := h.thick (dir:=dir) (n:=n) f lo hi run gap first hn
  have start : walk dir k 0 = k := by cases dir <;> simp [walk]
  have inside (n) (hn : n ≤ 22) : walk dir k n < j.s.Q := by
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
  have last : MemberRun j.A (Seventeen.baseAt j.A x (walk dir k 22)) a b := by
    refine h.run (inside 22 le_rfl) ⟨le_rfl,h.order⟩ (h.outside _ (inside 22 le_rfl) ?_)
    cases dir <;> simp only [walk,Bool.false_eq_true,ite_false,ite_true] at place ⊢ <;> omega
  have runs (n) (hn : n ≤ 22) : MemberRun j.A (Seventeen.baseAt j.A x (walk dir k n)) a b := by
    rcases Nat.lt_or_ge n 22 with q|q
    · cases n with
      | zero => rw [start]; exact run
      | succ n => exact (thick n (by omega)).1
    · rw [show n = 22 by omega]; exact last
  have links (n) (hn : n ≤ 21) (u) (hu : u ∈ Set.Icc (a+349*j.s.high) b) :
      j.contact (Seventeen.baseAt j.A x (walk dir k n)) dir u := by
    rcases Nat.lt_or_ge n 21 with q|q
    · exact (thick n (by omega)).2 u hu
    have date : u ∈ Set.Icc a b := ⟨le_self_add.trans hu.1,hu.2⟩
    rw [show n = 21 by omega]
    cases dir
    · simp only [walk,Bool.false_eq_true,ite_false] at place ⊢
      rw [show k-21 = k-22+1 by omega]
      exact back (k-22) (by omega) (.inl (by omega)) u date
    simp only [walk,ite_true] at place ⊢
    exact tied (k+21) (by omega) (.inr place) u date
  have firm (n) (hn : n ≤ 20) (u) (hu : u ∈ Set.Icc (a+349*j.s.high) b) :
      member j.A (Seventeen.baseAt j.A x (walk dir k (n+1))) u ∧
        guard j.A.M j.A.h (Seventeen.baseAt j.A x (walk dir k (n+1))) u true ∧
        braced (neighborsAt j.A (Seventeen.baseAt j.A x (walk dir k (n+1))) u) := by
    have date : u ∈ Set.Icc a b := ⟨le_self_add.trans hu.1,hu.2⟩
    have test := (runs (n+1) (by omega)).tests u date
    refine ⟨(runs (n+1) (by omega)).live u date,test,braced_of_links j.ground test ?_⟩
    intro side
    by_cases way : side = dir
    · rw [way]
      refine .inl ⟨links (n+1) (by omega) u hu,?_⟩
      rw [walk_near dir (by omega)]
      exact (runs (n+2) (by omega)).live u date
    have way' : side = !dir := by cases side <;> cases dir <;> simp_all
    rw [way']
    have eq := walk_near (j:=j) (x:=x) (k:=k) (n:=n) dir (by omega)
    have site : near j.A (Seventeen.baseAt j.A x (walk dir k (n+1))) (!dir) =
        Seventeen.baseAt j.A x (walk dir k n) := by
      have z := Gap15.back_site j.A (Seventeen.baseAt j.A x (walk dir k n)) dir
      rw [eq] at z
      exact z
    refine .inl ⟨?_,by rw [site]; exact (runs n (by omega)).live u date⟩
    have link := links n (by omega) u hu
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
    have link := links n (by omega) u hu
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

/-- Reads that find a member open leave its load alone and mark it if the load is 43. -/
theorem open_load (run : MemberRun j.A x u t)
    (bare : ∀ w, u < w+j.s.high → w ≤ t → anyExposed (readAt j.fields x w)) :
    (j.fields.repair (j.h x t)).healing = (j.fields.repair (j.h x u)).healing ∧
      ((j.fields.repair (j.h x u)).healing.val = healSpan → u+2*j.s.high ≤ t →
        (j.fields.repair (j.h x t)).decaying = true) := by
  have keep {b : Time} (ub : u ≤ b) (bt : b ≤ t) :
      (j.fields.repair (j.h x b)).healing = (j.fields.repair (j.h x u)).healing := by
    have part := run.during le_rfl ub bt
    obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x ub
    have all (i : ℕ) (h : i ≤ g.n) :
        (j.fields.repair (j.h x (g.date i))).healing = (j.fields.repair (j.h x u)).healing := by
      induction i with
      | zero => rw [g.first]
      | succ i ih =>
        have prev := Nat.le_of_succ_le h
        have o := ih prev
        by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
        · rw [eq]; exact o
        have strict : u < g.date (i+1) :=
          g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)
        obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g part h eq
        have live := part.active ⟨(g.point prev).1,(g.point prev).2.1⟩
        change j.h x w = j.h x (g.date i) at agree
        change (j.A.F (j.h x (g.date i))).kind.live at live
        rw [←agree] at live o
        obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ hit.called
          (by rw [j.fields.actor]; exact live)
          (by rw [j.fields.actor]; exact part.active ⟨(g.point h).1,(g.point h).2.1⟩)
        rw [real ⟨atTime j.h w,x,rfl⟩] at q
        have write := congrArg (fun z => z.1) q
        have ex := bare w (strict.trans hit.short) (hit.before.le.trans ((g.point h).2.1.trans bt))
        change (clearStep (readAt j.fields x w) (j.fields.delay (j.h x w)) _).1 =
          (j.fields.repair (j.h x (g.date (i+1)))).healing at write
        simp only [clearStep,ex,not_true_eq_false,false_and,decide_false,waitStep] at write
        exact write.symm.trans o
    have := all g.n le_rfl
    rwa [g.last] at this
  refine ⟨keep run.first le_rfl,fun full long => ?_⟩
  obtain ⟨w,e,d,z,auth⟩ := run.latest long
  have dw : w ∈ Set.Icc u t := ⟨e,d.le⟩
  obtain ⟨_,_,real,p⟩ := j.clearClock.update _ _ auth
    (by rw [j.fields.actor]; exact run.active dw)
    (by rw [j.fields.actor]; exact run.active ⟨run.first,le_rfl⟩)
  rw [real ⟨atTime j.h w,x,rfl⟩] at p
  have out := congrArg (fun u => u.2.1) p
  change (repairControl (readAt j.fields x w) (j.fields.delay (j.h x w))).2.1 =
    (j.fields.repair (j.h x t)).decaying at out
  rw [←out]
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  refine (slow_mark _ _ (bare w (e.trans_lt (lt_add_of_pos_right _ pos)) d.le)).2.1.mpr
    (.inr (.inr ⟨?_,.inl ?_⟩))
  · exact run.live w dw
  exact (congrArg Fin.val (keep e d.le)).trans full

/-- A member open on one side since c does not carry load 43 five dwells later, if it lives on for
271 dwells. -/
theorem open_light {side : Bool} (f : funded j.s) (run : MemberRun j.A x a t) (az : a ≤ c)
    (inner : ¬endCell side (j.markAt x t).toHead)
    (gap : ∀ w ∈ Set.Icc c t, ¬j.contact x side w)
    (long : c+271*j.s.high ≤ t) (lo : c+j.s.high ≤ v) (hi : v ≤ t) :
    (j.fields.repair (j.h x v)).healing.val ≠ healSpan := by
  intro full
  have big {s t : Time} (st : s ≤ t) : c+s*j.s.high ≤ c+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have cs : c ≤ c+j.s.high := le_self_add
  have three : c+3*j.s.high ≤ t := (big (by norm_num)).trans long
  have one : c+j.s.high ≤ t := lo.trans hi
  have bare (w) (cw : c+j.s.high < w+j.s.high) (wt : w ≤ t) : anyExposed (readAt j.fields x w) := by
    have cw' : c ≤ w := (lt_of_add_lt_add_right cw).le
    have m : (j.A.F (j.A.h x w)).kind = .member := run.live w ⟨az.trans cw',wt⟩
    have inner' : ¬endCell side (j.markAt x w).toHead := by
      unfold endCell index at inner ⊢
      rw [j.stored f run (az.trans cw') wt,←j.stored f run run.first le_rfl]
      exact inner
    exact ⟨side,(member_exposed _ _ m).mpr ⟨fun q => gap w ⟨cw',wt⟩ (read_link q),inner'⟩⟩
  have first := (open_load (run.during (az.trans cs) lo hi)
    (fun w h k => bare w h (k.trans hi))).1
  have start : (j.fields.repair (j.h x (c+j.s.high))).healing.val = healSpan :=
    (congrArg Fin.val first).symm.trans full
  have e₃ : c+j.s.high+2*j.s.high = c+3*j.s.high := by ring
  have hot := (open_load (run.during (az.trans cs) (e₃ ▸ le_self_add) three)
    (fun w h k => bare w h (k.trans three))).2 start e₃.le
  have dead := marked_falls f run az (u:=c+3*j.s.high) (z:=c) (by
    refine add_le_add_right ?_ _
    exact le_mul_of_one_le_left zero_le (by norm_num)) three inner gap hot
  refine absurd dead (not_lt.mpr ?_)
  rw [add_assoc,←add_mul]
  exact (big (by norm_num)).trans long

/-- The row goes on from pitch k in the direction. -/
abbrev onward (s : Level) (k : ℕ) (dir : Bool) : Prop := if dir then k+1 < s.Q else 0 < k

theorem beside_in (dir : Bool) (on : k < j.s.Q) (off : onward j.s k dir) : ∃ m < j.s.Q,
    near j.A (Seventeen.baseAt j.A x k) dir = Seventeen.baseAt j.A x m := by
  cases dir
  · simp only [onward,Bool.false_eq_true,ite_false] at off
    obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
    exact ⟨i,by omega,by rw [prior_site]⟩
  simp only [onward,ite_true] at off
  exact ⟨k+1,off,forward_site j.A x k⟩

theorem Fixed.onward_of (h : Fixed j x r a b) (on : k < j.s.Q) (date : t ∈ Set.Icc a b)
    (live : member j.A (Seventeen.baseAt j.A x k) t)
    (free : ¬endCell dir (j.markAt (Seventeen.baseAt j.A x k) t).toHead) : onward j.s k dir := by
  have addr : (j.markAt (Seventeen.baseAt j.A x k) t).toHead.addr.val = (k:ℤ) :=
    h.stay.aligned k on t date.1 date.2 live
  by_contra last
  apply free
  unfold endCell index
  rw [addr,Int.emod_eq_of_lt (Int.natCast_nonneg k) (by exact_mod_cast on)]
  cases dir
  · have z : k = 0 := by simpa [onward] using last
    rw [z]; rfl
  have z : j.s.Q ≤ k+1 := by simpa [onward] using last
  change (k:ℤ) = (j.s.Q:ℤ)-1
  omega

theorem Fixed.keep (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q) (off : onward j.s k dir)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b) (hv : a+41*j.s.high ≤ v) (vw : v ≤ w) (wb : w ≤ b)
    (meet : j.contact (Seventeen.baseAt j.A x k) dir v) : j.contact (Seventeen.baseAt j.A x k) dir w := by
  obtain ⟨n,on',site⟩ := beside_in (j:=j) (x:=x) dir on off
  have dv : v ∈ Set.Icc a b := ⟨le_self_add.trans hv,vw.trans wb⟩
  exact (h.lasts f on' site run (h.inner dir on dv (run.live v dv) off) hv vw wb meet).2

theorem Fixed.brim_charge {i : Time} (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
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

/-- An open side within the row, or the last age: what lets a marked member go. -/
def frayed (j : Stage p d) (x : ℤ) (k : ℕ) (t : Time) : Prop :=
  (∃ side, onward j.s k side ∧ ¬j.contact (Seventeen.baseAt j.A x k) side t) ∨
    (j.fields.repair (j.h (Seventeen.baseAt j.A x k) t)).age.val = j.s.U-1

/-- The marked last age aside, a member lost at b was open on one side ever since 41 dwells after a. -/
theorem Fixed.frayed_back (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (live : member j.A (Seventeen.baseAt j.A x k) b)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A x k) b w)
    (lost : ¬member j.A (Seventeen.baseAt j.A x k) w)
    (dry : frayed j x k b → ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) b)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) b)).age.val)) :
    ∀ v ∈ Set.Icc (a+41*j.s.high) b, frayed j x k v := by
  have here : b ∈ Set.Icc a b := ⟨h.order,le_rfl⟩
  have run := h.run on here live
  have m : (j.readControl (Seventeen.baseAt j.A x k) b).center.2.kind = .member := live
  rcases departure (j.physical (atTime j.h b) _ _ act.called) m lost with fin|⟨_,_,why⟩
  · have last : (j.fields.repair (j.h (Seventeen.baseAt j.A x k) b)).age.val = j.s.U-1 := fin.1.1
    have : 210 ≤ j.s.Q := (stages j.s).1
    have : 4*j.s.Q ≤ j.s.U := by unfold Level.U; omega
    exact (dry (.inr last) ⟨fin.2,by omega⟩).elim
  obtain ⟨side,off,gap,_⟩ := h.brim_charge f on run here why
  exact fun v hv => .inl ⟨side,off,fun meet => gap (h.keep f on off run hv.1 hv.2 le_rfl meet)⟩

/-- After 699 dwells with constant membership a member that is not doomed beyond age U-2Q is lost only if
its mark timer had nearly run out. It was open on one side since 41 dwells after the start. -/
theorem Fixed.loss (h : Fixed j x r a b) (f : funded j.s) (left : 45 ≤ r.L)
    (right : r.R+45 ≤ j.s.Q) (lk : r.L ≤ k) (kr : k < r.R)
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
    have deep := (h.cut warm last le_rfl).deep (dir:= !side) f (by omega) (by omega)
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
end
end Gacs.Paper.Frontier.Stage.Support
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.thick
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.reach
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.middle
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.deep
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.loss
#print axioms Gacs.Paper.Frontier.Stage.Support.open_load
