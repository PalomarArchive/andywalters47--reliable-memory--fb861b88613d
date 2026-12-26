module

public import Mine.TracesRun
public import Mine.TracesStep
public import Mine.SeamHue
public import Gacs.Paper.Gap15.OuterLoss
public import Gacs.Paper.S17.Relight.ScarLocate
public import Finish.LostAt
public import Finish.RowOn
public import Finish.Sweep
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

/-! Where no member comes or goes, no bid is lost. The bidder is open on its left, so it is linked to 21
members on its right and through them to the exterior. It cannot be dying, its clock is not at the date
of a doomed member, and if its own mark came on it would be dead before the stretch ends. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.unusedTactic false
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {r : Rims j.s} {a b c g t u w : Time}
  {k m n : ℕ}

/-- A physical link is a pair in the control read, whose side cell is the neighbour itself. -/
theorem read_side {dir : Bool} (test : guard j.M j.A.h y u true) (link : j.contact y dir u) :
    Thirteen.paired (Control.cells (j.readControl y u)) dir ∧
      (j.readControl y u).side dir = j.cell (j.A.h (Gap15.near j.A y dir) u) := by
  have adj := observesSide (j:=dir) j.issuer (j.ground.regular.legal u) test
    (j.ground.letters _ link.1).1 (j.ground.letters _ link.2.1) (p.fits_ink j.n link.2.2.2.1)
  have e : (j.readControl y u).side dir = j.cell (j.A.h (Gap15.near j.A y dir) u) := by
    let i := Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) y
    change j.cell ((ports j.M.L i).side dir) = _
    change (ports j.M.L i).adjacent dir = true at adj
    simp only [ports] at adj ⊢
    split at adj
    · rename_i on
      rw [ite_eq_left on.2]
      exact congrArg j.cell (Gap15.contactSite (A:=j.A) (x:=y) (t:=u) (j:=dir) adj)
    contradiction
  refine ⟨⟨adj,?_⟩,e⟩
  change siblings (j.occupant y u) ((j.readControl y u).side dir).2.repair.toCell dir
  rw [e]
  exact link

/-- A member linked to members on both sides for two dwells shows no death flag. -/
theorem linked_rest (run : MemberRun j.A y a b) (view₀ : viewed j.A y u) (date : u ∈ Set.Icc a b)
    (since₀ : a+2*j.A.M.P.upper ≤ u)
    (link : ∀ dir, ∀ w ∈ Set.Icc a b, j.contact y dir w)
    (peer : ∀ dir, ∀ w ∈ Set.Icc a b, member j.A (Gap15.near j.A y dir) w) :
    (j.cell (j.A.h y u)).2.death.dying = false := by
  have warm : j.A.M.P.upper ≤ u := by
    refine le_trans ?_ since₀
    rw [two_mul]
    exact le_add_self.trans le_add_self
  obtain ⟨w,wu,near₀,read⟩ := recent_input j.ground view₀ (run.active date) warm
  have dw : w ∈ Set.Icc a b :=
    ⟨le_of_add_le_add_right (since₀.trans near₀.le),wu.le.trans date.2⟩
  have act : Control.Follows (j.readControl y w) (j.cell (j.A.h y u)).2 :=
    j.physical (atTime j.A.h w) y _ read
  refine Control.rested act (run.live w dw) (run.live u date) (Control.linked_call (run.live w dw) ?_)
  intro dir
  obtain ⟨pair,side⟩ := read_side (run.tests w dw) (link dir w dw)
  refine .inr ⟨pair,?_⟩
  rw [side]
  exact peer dir w dw

namespace Support

/-- Pitches linked to the exterior do not read the date U−2Q on the stored clock. -/
theorem off_date {f : ℕ → Cell j.s} (still : Shift.back = 0) (size : 1000 ≤ j.s.Q)
    (links : ∀ n < 21, siblings (f n) (f (n+1)) true)
    (young : (f 21).age.on+4*j.s.Q < j.s.U) : (f 0).age.val ≠ j.s.U-2*j.s.Q := by
  intro eq
  rw [on_still still] at young
  have big : j.s.stop+4*j.s.Q = j.s.U := rfl
  have all (n : ℕ) (hn : n ≤ 21) :
      (f n).age.val ≤ j.s.U-2*j.s.Q+n ∧ j.s.U-2*j.s.Q ≤ (f n).age.val+n := by
    induction n with
    | zero => omega
    | succ n ih =>
      obtain ⟨hi,lo⟩ := ih (by omega)
      have near₀ : (f n).age.val ≤ (f (n+1)).age.val+1 ∧ (f (n+1)).age.val ≤ (f n).age.val+1 := by
        rcases (links n (by omega)).2.2.1 with w|w
        · rcases w.1 with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
        rcases w.crossing with ⟨_,p,q⟩|⟨_,p,q⟩ <;> omega
      omega
  have := (all 21 le_rfl).2
  omega

/-- The right-hand neighbour in a read of a linked pitch. -/
theorem Fixed.port (h : Fixed j x r a b) (on : k+1 < j.s.Q) (date : w ∈ Set.Icc a b)
    (run : MemberRun j.A (Seventeen.baseAt j.A x k) a b) (peer : MemberRun j.A (Seventeen.baseAt j.A x (k+1)) a b)
    (link : j.contact (Seventeen.baseAt j.A x k) true w) :
    Control.fieldPort (j.readControl (Seventeen.baseAt j.A x k) w) true ∧
      (j.readControl (Seventeen.baseAt j.A x k) w).side true = j.cell (j.A.h (Seventeen.baseAt j.A x (k+1)) w) := by
  obtain ⟨pair,side⟩ := read_side (run.tests w date) link
  rw [forward_site] at side
  refine ⟨⟨⟨pair,h.inner true (by omega) date (run.live w date) (by simpa using on)⟩,run.live w date,?_⟩,side⟩
  change ((j.readControl (Seventeen.baseAt j.A x k) w).side true).2.kind = .member
  rw [side]
  exact peer.live w date

/-- In an unmarked exterior the counts to the right grow by one every two dwells. -/
theorem Fixed.outer_count (h : Fixed j x r a b)
    (clean : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc a b, (stateRow j.r j.h x w k).doomed = false)
    (bond : ∀ k, r.R ≤ k → k+1 < j.s.Q → ∀ w ∈ Set.Icc a b, joint j.A x w k) (n : ℕ) :
    ∀ k, r.R ≤ k → k+n < j.s.Q → ∀ t ∈ Set.Icc (a+(n:Time)*(2*j.A.M.P.upper)) b,
      healSpan ≤ ((j.cell (j.A.h (Seventeen.baseAt j.A x k) t)).2.doomDepth true).val ∨
        n < ((j.cell (j.A.h (Seventeen.baseAt j.A x k) t)).2.doomDepth true).val := by
  induction n with
  | zero =>
    intro k _ _ t _
    exact .inr ((j.cell (j.A.h (Seventeen.baseAt j.A x k) t)).2.doomDepth true).property.1
  | succ n ih =>
    intro k rk on t ht
    have start : a+(n:Time)*(2*j.A.M.P.upper)+2*j.A.M.P.upper ≤ t :=
      (by push_cast; ring : a+(n:Time)*(2*j.A.M.P.upper)+2*j.A.M.P.upper =
        a+((n+1:ℕ):Time)*(2*j.A.M.P.upper)) ▸ ht.1
    have dt : t ∈ Set.Icc a b := ⟨le_self_add.trans ht.1,ht.2⟩
    have run := h.run (by omega) ⟨le_rfl,h.order⟩ (h.outside k (by omega) (.inr rk))
    have peer := h.run (by omega) ⟨le_rfl,h.order⟩ (h.outside (k+1) (by omega) (.inr (by omega)))
    obtain ⟨w,cw,wt,act⟩ := call_back run (inspect (h.safe k (by omega)) dt.1 dt.2) le_self_add start ht.2
    have dw : w ∈ Set.Icc a b := ⟨le_self_add.trans cw,wt.le.trans ht.2⟩
    have link : j.contact (Seventeen.baseAt j.A x k) true w := by
      unfold contact
      rw [forward_site]
      exact bond k rk (by omega) w dw
    obtain ⟨port,side⟩ := h.port (by omega) dw run peer link
    have up := count_up act (run.live t dt) port (by
      rw [side]
      exact (clean k (by omega) rk w dw).trans (clean (k+1) (by omega) (by omega) w dw).symm)
    rw [side] at up
    have old := ih (k+1) (by omega) (by omega) w ⟨cw,dw.2⟩
    omega

/-- Counting to the left from a pitch open on its left, the counts are at most the distance. -/
theorem Fixed.inner_count (h : Fixed j x r a b)
    (runs : ∀ i ≤ n, MemberRun j.A (Seventeen.baseAt j.A x (m+i)) a b) (room : m+n < j.s.Q)
    (bare : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x m) false w) :
    ∀ i ≤ n, ∀ t ∈ Set.Icc (a+((i+1:ℕ):Time)*(2*j.A.M.P.upper)) b,
      ((j.cell (j.A.h (Seventeen.baseAt j.A x (m+i)) t)).2.doomDepth false).val ≤ i+1 := by
  intro i
  induction i with
  | zero =>
    intro hi t ht
    have start : a+2*j.A.M.P.upper ≤ t := by simpa using ht.1
    have dt : t ∈ Set.Icc a b := ⟨le_self_add.trans ht.1,ht.2⟩
    have run := runs 0 hi
    obtain ⟨w,cw,wt,act⟩ := call_back run (inspect (h.safe (m+0) (by omega)) dt.1 dt.2) le_rfl start ht.2
    have dw : w ∈ Set.Icc a b := ⟨cw,wt.le.trans ht.2⟩
    rcases count_low act (run.live t dt) false with low|⟨port,_⟩
    · exact low
    refine (bare w dw ?_).elim
    have s := port.1.1.2
    change siblings (j.occupant (Seventeen.baseAt j.A x (m+0)) w)
      ((j.readControl (Seventeen.baseAt j.A x (m+0)) w).side false).2.repair.toCell false at s
    rw [site_read port.1.1.1] at s
    exact s
  | succ i ih =>
    intro hi t ht
    have start : a+((i+1:ℕ):Time)*(2*j.A.M.P.upper)+2*j.A.M.P.upper ≤ t :=
      (by push_cast; ring : a+((i+1:ℕ):Time)*(2*j.A.M.P.upper)+2*j.A.M.P.upper =
        a+((i+1+1:ℕ):Time)*(2*j.A.M.P.upper)) ▸ ht.1
    have dt : t ∈ Set.Icc a b := ⟨le_self_add.trans ht.1,ht.2⟩
    have run := runs (i+1) hi
    obtain ⟨w,cw,wt,act⟩ := call_back run (inspect (h.safe (m+(i+1)) (by omega)) dt.1 dt.2)
      le_self_add start ht.2
    rcases count_low act (run.live t dt) false with low|⟨port,low⟩
    · omega
    have side := site_read port.1.1.1
    have back : Gap15.near j.A (Seventeen.baseAt j.A x (m+(i+1))) false = Seventeen.baseAt j.A x (m+i) :=
      prior_site j.A x (m+i)
    rw [back] at side
    rw [side] at low
    have old := ih (by omega) w ⟨cw,wt.le.trans ht.2⟩
    omega

/-- **The rule for late marks clears them.** In a late window a pitch linked for 80 dwells to the unmarked
exterior carries no mark at the date U−2Q. -/
theorem Fixed.swept (h : Fixed j x r a b) (f : funded j.s) (turned : Shift.back ≠ 0)
    (right : r.R+46 ≤ j.s.Q)
    (clean : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc a b, serene (stateRow j.r j.h x w k))
    (bond : ∀ k, r.R ≤ k → k+1 < j.s.Q → ∀ w ∈ Set.Icc a b, joint j.A x w k)
    {m : ℕ} (left : 0 < m) (mr : m < r.R) (close : r.R ≤ m+20) (run : MemberRun j.A (Seventeen.baseAt j.A x m) a b)
    (bare : ∀ w ∈ Set.Icc a b, ¬j.contact (Seventeen.baseAt j.A x m) false w)
    {u : Time} (date : u ∈ Set.Icc (a+427*j.A.M.P.upper) b)
    (age : (stateRow j.r j.h x u m).age.val = j.s.U-2*j.s.Q) :
    (stateRow j.r j.h x u m).doomed = false := by
  have white : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc a b, (stateRow j.r j.h x w k).doomed = false :=
    fun k on rk w hw => ((clean k on rk w hw).resolve_left turned).2
  have dd : delta = 21 := rfl
  have hh : healSpan = 43 := rfl
  have tiny : 210 ≤ j.s.Q := (stages j.s).1
  have big : j.s.stop+4*j.s.Q = j.s.U := rfl
  have gapped := (Seventeen.decision_room j.s).2
  have less {q q' : Time} (hq : q ≤ q') : a+q*j.A.M.P.upper ≤ a+q'*j.A.M.P.upper :=
    add_le_add_right (mul_le_mul_of_nonneg_right hq zero_le) _
  obtain ⟨s,us⟩ : ∃ s, u = s+78*j.A.M.P.upper :=
    ⟨u-78*j.A.M.P.upper,(tsub_add_cancel_of_le (le_trans (mul_le_mul_of_nonneg_right
      (by norm_num) zero_le) (le_add_self.trans date.1))).symm⟩
  have early : a+349*j.A.M.P.upper ≤ s := by
    refine le_of_add_le_add_right (a:=78*j.A.M.P.upper) ?_
    rw [add_assoc,←add_mul,←us]
    norm_num
    exact date.1
  have as : a ≤ s := le_self_add.trans early
  have su : s ≤ u := us ▸ le_self_add
  have sb : s ≤ b := su.trans date.2
  have long : a+349*j.A.M.P.upper ≤ b := early.trans sb
  have ds {w : Time} (sw : s ≤ w) (wu : w ≤ u) : w ∈ Set.Icc a b := ⟨as.trans sw,wu.trans date.2⟩
  have root (i : ℕ) (hi : i ≤ 20) := h.rooted f (k:=m) (n:=i) (by omega) run bare long (by omega) hi
  have runs : ∀ i ≤ 21, MemberRun j.A (Seventeen.baseAt j.A x (m+i)) a b := by
    intro i hi
    cases i with
    | zero => exact run
    | succ i => exact (root i (by omega)).1
  have link (i : ℕ) (hi : i ≤ 20) {w : Time} (sw : s ≤ w) (wu : w ≤ u) :
      j.contact (Seventeen.baseAt j.A x (m+i)) true w :=
    (root i hi).2 w ⟨early.trans sw,wu.trans date.2⟩
  have ages {w : Time} (sw : s ≤ w) (wu : w ≤ u) (i : ℕ) (hi : i ≤ 21) :
      (stateRow j.r j.h x w (m+i)).age.val ≤ j.s.U-2*j.s.Q+170+i ∧
        j.s.U-2*j.s.Q ≤ (stateRow j.r j.h x w (m+i)).age.val+170+i := by
    have dw := ds sw wu
    have span : u ≤ w+((78:ℕ):Time)*j.s.high := by
      rw [us]
      exact add_le_add_left sw _
    have turn := stored_drift (n:=78) (run.during dw.1 wu date.2) span rfl age
    change (_ ≤ (stateRow j.r j.h x w m).age.val+(2*78+2) ∧ (stateRow j.r j.h x w m).age.val ≤ _) ∨
      (stateRow j.r j.h x w m).age.val+j.s.U ≤ _ ∨ _ ≤ (stateRow j.r j.h x w m).age.val+(2*78+2) at turn
    have lt : (stateRow j.r j.h x w m).age.val < j.s.U := (stateRow j.r j.h x w m).age.isLt
    refine near_date (f:=fun i => stateRow j.r j.h x w (m+i)) tiny le_rfl ?_ ?_ ?_ i hi
    · intro n hn
      have q := link n (by omega) sw wu
      unfold contact at q
      rw [forward_site] at q
      exact q
    · show (stateRow j.r j.h x w m).age.val ≤ j.s.U-2*j.s.Q+170
      omega
    show j.s.U-2*j.s.Q ≤ (stateRow j.r j.h x w m).age.val+170
    omega
  have warm {q : ℕ} {t : Time} (ht : s+(q:Time)*(4*j.A.M.P.upper) ≤ t) : s ≤ t := le_self_add.trans ht
  have half (q i : ℕ) (hi : i ≤ 20)
      (ih : ∀ w ∈ Set.Icc (s+(q:Time)*(4*j.A.M.P.upper)) u, (stateRow j.r j.h x w (m+i+1)).doomed = false ∧
        healSpan ≤ ((j.cell (j.A.h (Seventeen.baseAt j.A x (m+i+1)) w)).2.doomDepth true).val) :
      ∀ z ∈ Set.Icc (s+(q:Time)*(4*j.A.M.P.upper)+2*j.A.M.P.upper) u,
        (stateRow j.r j.h x z (m+i)).doomed = false := by
    have on : m+i+1 < j.s.Q := by omega
    have me := runs i (by omega)
    have peer : MemberRun j.A (Seventeen.baseAt j.A x (m+i+1)) a b := (root i hi).1
    intro z hz
    have dz := ds (le_self_add.trans (le_self_add.trans hz.1)) hz.2
    obtain ⟨w,cw,wz,act⟩ := call_back me (inspect (h.safe (m+i) (by omega)) dz.1 dz.2)
      (as.trans le_self_add) hz.1 dz.2
    have sw := warm cw
    have wu := wz.le.trans hz.2
    have dw := ds sw wu
    obtain ⟨port,side⟩ := h.port on dw me peer (link i hi sw wu)
    obtain ⟨pale,full⟩ := ih w ⟨cw,wu⟩
    obtain ⟨hi',lo'⟩ := ages sw wu i (by omega)
    by_contra hot
    have flag : (stateRow j.r j.h x z (m+i)).doomed = true := by simpa using hot
    have late : j.s.U < (Control.cells (j.readControl (Seventeen.baseAt j.A x (m+i)) w)).center.age.val+
        7*j.s.Q := by
      change j.s.U < (stateRow j.r j.h x w (m+i)).age.val+7*j.s.Q
      omega
    have off : (Control.cells (j.readControl (Seventeen.baseAt j.A x (m+i)) w)).center.age.val ≠
        j.s.process := by
      change (stateRow j.r j.h x w (m+i)).age.val ≠ j.s.process
      omega
    refine (mark_out act (me.live w dw) (me.live z dz) late off flag).2 (.inl ⟨late,true,⟨port,?_,?_⟩,?_⟩)
    · change (((j.readControl (Seventeen.baseAt j.A x (m+i)) w).side true).2.doomDepth true).val = healSpan
      rw [side]
      exact le_antisymm ((j.cell (j.A.h (Seventeen.baseAt j.A x (m+i+1)) w)).2.doomDepth true).property.2 full
    · have low := h.inner_count (m:=m) (n:=20) (fun i hi => runs i (by omega)) (by omega) bare i hi w ⟨?_,dw.2⟩
      · change ((j.cell (j.A.h (Seventeen.baseAt j.A x (m+i)) w)).2.doomDepth false).val < healSpan
        omega
      refine le_trans ?_ (early.trans sw)
      rw [←mul_assoc]
      refine less ?_
      have : ((i+1:ℕ):Time) ≤ ((21:ℕ):Time) := Nat.cast_le.mpr (by omega)
      refine (mul_le_mul_of_nonneg_right this zero_le).trans ?_
      norm_num
    change ((j.readControl (Seventeen.baseAt j.A x (m+i)) w).side true).2.core.val.doomed = false
    rw [side]
    exact pale
  have main : ∀ q k, k+q = r.R → m ≤ k → ∀ t ∈ Set.Icc (s+(q:Time)*(4*j.A.M.P.upper)) u,
      (stateRow j.r j.h x t k).doomed = false ∧
        healSpan ≤ ((j.cell (j.A.h (Seventeen.baseAt j.A x k) t)).2.doomDepth true).val := by
    intro q
    induction q with
    | zero =>
      intro k kq _ t ht
      have dt := ds (warm ht.1) ht.2
      refine ⟨white k (by omega) (by omega) t dt,?_⟩
      have full := h.outer_count white bond 42 k (by omega) (by omega) t ⟨?_,dt.2⟩
      · omega
      refine le_trans ?_ (early.trans (warm ht.1))
      rw [←mul_assoc]
      exact less (by norm_num)
    | succ q ih =>
      intro k kq mk t ht
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le mk
      have hi : i ≤ 20 := by omega
      have on : m+i+1 < j.s.Q := by omega
      have me := runs i (by omega)
      have peer : MemberRun j.A (Seventeen.baseAt j.A x (m+i+1)) a b := (root i hi).1
      have half := half q i hi (ih (m+i+1) (by omega) (by omega))
      have start : s+(q:Time)*(4*j.A.M.P.upper)+2*j.A.M.P.upper+2*j.A.M.P.upper ≤ t :=
        (by push_cast; ring : s+(q:Time)*(4*j.A.M.P.upper)+2*j.A.M.P.upper+2*j.A.M.P.upper =
          s+((q+1:ℕ):Time)*(4*j.A.M.P.upper)) ▸ ht.1
      have dt := ds (warm ht.1) ht.2
      refine ⟨half t ⟨le_self_add.trans start,ht.2⟩,?_⟩
      obtain ⟨w,cw,wt,act⟩ := call_back me (inspect (h.safe (m+i) (by omega)) dt.1 dt.2)
        (as.trans (le_self_add.trans le_self_add)) start dt.2
      have low := le_self_add.trans cw
      have wu := wt.le.trans ht.2
      have dw := ds (warm low) wu
      obtain ⟨port,side⟩ := h.port on dw me peer (link i hi (warm low) wu)
      obtain ⟨pale,full⟩ := ih (m+i+1) (by omega) (by omega) w ⟨low,wu⟩
      have up := count_up act (me.live t dt) port (by
        rw [side]
        exact (half w ⟨cw,wu⟩).trans pale.symm)
      rw [side] at up
      omega
  refine half (r.R-m-1) 0 (by omega) (fun w hw => main (r.R-m-1) (m+0+1) (by omega) (by omega) w hw) u ⟨?_,le_rfl⟩
  rw [us,add_assoc,←mul_assoc,←add_mul]
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
  have : ((r.R-m-1:ℕ):Time) ≤ ((19:ℕ):Time) := Nat.cast_le.mpr (by omega)
  refine (add_le_add_left (mul_le_mul_of_nonneg_right this zero_le) _).trans ?_
  norm_num

/-- In a stretch with constant membership no bid is seen lost, 429 dwells after its start and 267 before
its end. -/
theorem Fixed.no_bid_at (h : Fixed j x r a b) (f : funded j.s) (size : 1000 ≤ j.s.Q)
    (left : 0 < r.L) (right : r.R < j.s.Q)
    (young : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc a b, (stateRow j.r j.h x w k).age.on+4*j.s.Q < j.s.U)
    (clean : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc a b, serene (stateRow j.r j.h x w k))
    (bond : ∀ k, r.R ≤ k → k+1 < j.s.Q → ∀ w ∈ Set.Icc a b, joint j.A x w k)
    (ac : a ≤ c) (start : a+429*j.A.M.P.upper ≤ t) (stop : g+267*j.A.M.P.upper ≤ b) :
    ¬Chain.LostAt j x r c g t := by
  rintro ⟨n,m,v,ln,nm,mn,mr,central,_,cv,vt,_,tg,missing,donor,wish,lost⟩
  have ct : c < t := cv.trans_lt vt
  have gb : g ≤ b := le_self_add.trans stop
  have tb : t ≤ b := tg.trans gb
  have dt : t ∈ Set.Icc a b := ⟨ac.trans ct.le,tb⟩
  have width := r.middle left right
  unfold delta at width central
  have room : m+21 < j.s.Q := by
    unfold center at central
    omega
  have on : m < j.s.Q := by omega
  have wide' : r.R+46 ≤ j.s.Q := by
    unfold center at central
    omega
  have run := h.run on ⟨ac.trans cv,vt.le.trans tb⟩ (show member j.A _ v from donor.1)
  have warm : j.A.M.P.upper ≤ t := by
    refine le_trans ?_ start
    exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 429)).trans le_add_self
  obtain ⟨u,ut,near₀,read⟩ := recent_input j.ground (inspect (h.safe m on) dt.1 dt.2)
    (run.active dt) warm
  have act : Control.Follows (j.readControl (Seventeen.baseAt j.A x m) u)
      (j.cell (j.A.h (Seventeen.baseAt j.A x m) t)).2 :=
    j.physical (atTime j.A.h u) _ _ read
  have early : a+427*j.A.M.P.upper ≤ u := by
    refine le_of_add_le_add_right (a:=2*j.A.M.P.upper) ?_
    rw [add_assoc,←add_mul]
    norm_num
    exact start.trans near₀.le
  have more {q : Time} (hq : q ≤ 427) : a+q*j.A.M.P.upper ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hq zero_le) _).trans early
  have late : u ∈ Set.Icc (a+349*j.A.M.P.upper) b := ⟨more (by norm_num),ut.le.trans tb⟩
  have du : u ∈ Set.Icc a b := ⟨le_self_add.trans late.1,late.2⟩
  have long : a+349*j.A.M.P.upper ≤ b := late.1.trans late.2
  have ann := Control.bid_read act (run.active dt).1 wish
  have shut : ¬j.contact (Seventeen.baseAt j.A x m) false u := fun q =>
    ann.1.1.2.1 (read_side (run.tests u du) q).1
  have bare := h.open_side f nm mn room dt missing run late shut
  have root (i : ℕ) (hi : i ≤ 20) := h.rooted f (k:=m) (n:=i) (by omega) run bare long room hi
  obtain ⟨pair,side⟩ := read_side (run.tests u du) ((root 0 (by omega)).2 u late)
  have next := forward_site j.A x m
  have peer : MemberRun j.A (Seventeen.baseAt j.A x (m+1)) a b := (root 0 (by omega)).1
  rw [next] at side
  have mate : ((j.readControl (Seventeen.baseAt j.A x m) u).side true).2.kind = .member := by
    rw [side]
    exact peer.live u du
  have awake : ((j.readControl (Seventeen.baseAt j.A x m) u).side true).2.death.dying = false := by
    rw [side]
    have back := prior_site j.A x m
    have fore := forward_site j.A x (m+1)
    refine linked_rest (peer.during (le_self_add (b:=349*j.A.M.P.upper)) long le_rfl)
      (inspect (h.safe (m+1) (by omega)) du.1 du.2) late ?_ ?_ ?_
    · rw [add_assoc,←add_mul]
      exact more (by norm_num)
    · intro dir w hw
      cases dir
      · have := opposite_contact.mpr ((root 0 (by omega)).2 w hw)
        rw [Nat.add_zero,next] at this
        exact this
      exact (root 1 (by omega)).2 w hw
    intro dir w hw
    have ww : w ∈ Set.Icc a b := ⟨le_self_add.trans hw.1,hw.2⟩
    cases dir
    · rw [back]
      exact run.live w ww
    rw [fore]
    exact (root 1 (by omega)).1.live w ww
  have mid : (Control.cells (j.readControl (Seventeen.baseAt j.A x m) u)).center.doomed = true →
      (Control.cells (j.readControl (Seventeen.baseAt j.A x m) u)).center.age.val ≠ j.s.U-2*j.s.Q := by
    intro mark
    by_cases still : Shift.back = 0
    · refine off_date (f:=fun i => j.occupant (Seventeen.baseAt j.A x (m+i)) u) still size ?_ ?_
      · intro i hi
        have := (root i (by omega)).2 u late
        unfold contact at this
        rw [forward_site] at this
        exact this
      exact young (m+21) room (by omega) u du
    intro age
    have none := h.swept f still wide' clean bond (by omega) mr (by omega) run bare ⟨early,du.2⟩ age
    exact Bool.false_ne_true (none.symm.trans mark)
  have site : (j.cell (j.A.h (Seventeen.baseAt j.A x m) t)).2.repair.addr =
      (Control.cells (j.readControl (Seventeen.baseAt j.A x m) u)).center.addr := by
    apply Subtype.ext
    exact (h.stay.aligned m on t dt.1 dt.2 (run.live t dt)).trans
      (h.stay.aligned m on u du.1 du.2 (run.live u du)).symm
  rcases Control.still_gives act (run.live t dt) ann ⟨pair,fun _ => mate⟩
    (h.inner true on du (run.live u du) (by simp; omega)) mate awake mid site
    (j.unit_on act (run.live u du) (run.live t dt)) with hot|good
  · have db : b ∈ Set.Icc a b := ⟨h.order,le_rfl⟩
    have falls := marked_falls (side:=false) (z:=a) (u:=t) f run le_rfl
      (le_trans (add_le_add_right (le_mul_of_one_le_left zero_le
        (by norm_num : (1:Time) ≤ 400)) _)
        ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (400:Time) ≤ 429) zero_le) _).trans start)) tb
      (h.inner false on db (run.live b db) (by simp; omega)) bare hot
    have tail : t+266*j.s.high ≤ g+267*j.A.M.P.upper :=
      add_le_add tg (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    exact lt_irrefl _ (falls.trans_le (tail.trans stop))
  exact lost good

theorem Fixed.no_bid (h : Fixed j x r a b) (f : funded j.s) (size : 1000 ≤ j.s.Q)
    (left : 0 < r.L) (right : r.R < j.s.Q)
    (young : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc a b, (stateRow j.r j.h x w k).age.on+4*j.s.Q < j.s.U)
    (clean : ∀ k < j.s.Q, r.R ≤ k → ∀ w ∈ Set.Icc a b, serene (stateRow j.r j.h x w k))
    (bond : ∀ k, r.R ≤ k → k+1 < j.s.Q → ∀ w ∈ Set.Icc a b, joint j.A x w k)
    (start : a+440*j.A.M.P.upper ≤ c) (stop : g+267*j.A.M.P.upper ≤ b) :
    ¬Chain.LostBid j x r c g := by
  intro bid
  obtain ⟨t,n,m,v,ln,nm,mn,mr,central,wide,cv,vt,rest⟩ := bid.at_
  exact h.no_bid_at f size left right young clean bond (le_self_add.trans start)
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (start.trans (cv.trans vt.le))) stop
    ⟨n,m,v,ln,nm,mn,mr,central,wide,cv,vt,rest⟩
end Support
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Support.Fixed.no_bid
