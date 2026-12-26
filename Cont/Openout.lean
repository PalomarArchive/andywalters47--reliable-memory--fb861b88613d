module

public import Cont.Outcome

/-! **The outcome of a row with a loose start.** `low_outcome` and `settled_outcome` ask that the row is settled: a full row of members
with a LOW middle clock at every time of two upper dwells. Here the clock is bounded at the first date only, by `openingAge`, the start
condition of a stretch. The rows of the two dwells are rows of members in one period (the member part of `settled`).

The clock of the two dwells comes from the cell at the pitch 0. It has no member neighbour on the left, so a frozen call cannot move its
age (`frozen_edge`), and a call which is not frozen adds one at most. Two changes are a lower dwell apart, so its age rises by three at
most in two upper dwells, and the other ages of a row in one period are within Q of it.

`openingAge` is never unfolded. Its content is read at one place, `opening_rate`, by a proof with two branches, one for each of the two
definitions (age ≤ Q, and 264·age ≤ R·Q, alone or with a second bound), so that the file compiles against both libraries.

The constant 264 = 2·p₁: one age costs p₁ = 132 calls, and the lower dwell of the upper level leaves R·Q calls of the period free. So a
stretch pays that dwell only if it starts below R·Q/132 ages. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- **A frozen member at the pitch 0 keeps its age**: it has no matched member on its left to move between. -/
theorem frozen_edge (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member) (ice : (cells i).center.frozen.val ≠ 0)
    (edge : (cells i).center.addr.val = 0) : z.core.val.age.val = (cells i).center.age.val := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨fin,nt,_⟩
  swap
  · exact (ice (fin.2.2.2.1.resolve_right fun h => nt (.inl h.2.1))).elim
  rw [e] at eq
  have aa : z.core.val.age = ageOut i := congrArg Head.age eq
  rw [aa,ageOut,ite_eq_left ⟨m,ice⟩]
  unfold rephase
  split_ifs with mv
  rotate_left
  · rfl
  · rfl
  exfalso
  obtain ⟨_,_,_,_,mt,_⟩ := mv
  have nx : ((cells i).side false).addr.val = (cells i).center.addr.val+sign false := (mt false).2.next
  have ge : 0 ≤ ((cells i).side false).addr.val := (mt false).2.that.2.1
  rw [edge] at nx
  simp only [sign,Bool.false_eq_true,ite_false] at nx
  omega

end call

section row
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m : ℕ}

/-- **One date of the member at the pitch 0**, below the last age: its age stays or goes one up. -/
theorem edge_walk (S : Ext.Site j (pt j z 0) a N) (nN : n+1 ≤ N) (c0 : claim j z 0 (date a n)) (c1 : claim j z 0 (date a (n+1)))
    (low : rowAge j z a 0 n < j.s.U-1) :
    rowAge j z a 0 (n+1) = rowAge j z a 0 n ∨ rowAge j z a 0 (n+1) = rowAge j z a 0 n+1 := by
  by_cases same : j.A.h (pt j z 0) (date a (n+1)) = j.A.h (pt j z 0) (date a n)
  · left
    unfold rowAge
    rw [same]
  have mem : (j.A.F (j.A.h (pt j z 0) (date a n))).kind = .member := c0.1
  have ad : (j.A.F (j.A.h (pt j z 0) (date a n))).addr.val = 0 := c0.2
  obtain ⟨u,q,held⟩ := S.follows nN same (by rw [show (j.A.F _).kind = .member from c1.1]; trivial)
  have f := j.physical (atTime j.A.h u) (pt j z 0) _ q.called
  unfold rowAge at low ⊢
  rw [← held] at mem ad low ⊢
  by_cases cold : (j.A.F (j.A.h (pt j z 0) u)).frozen.val = 0
  · exact (calm_owed f mem c1.1 cold (.inr low)).1
  · exact .inl (frozen_edge f mem c1.1 cold ad)

/-- The age at the pitch 0 rises by one for each change, and the changes are a lower dwell apart. -/
theorem edge_slow (S : Ext.Site j (pt j z 0) a N) (mn : m ≤ n) (nN : n ≤ N) (short : n ≤ m+3*lowN j.s)
    (on : ∀ i, m ≤ i → i ≤ n → claim j z 0 (date a i)) (low : rowAge j z a 0 m+5 < j.s.U) :
    ∃ q, rowAge j z a 0 n ≤ rowAge j z a 0 m+q ∧
      (q = 0 ∨ ∃ c, switch j.A.h (pt j z 0) (date a c) ∧ m+1+(q-1)*lowN j.s ≤ c ∧ c ≤ n) := by
  induction n, mn using Nat.le_induction with
  | base => exact ⟨0,le_rfl,.inl rfl⟩
  | succ n mn ih =>
    obtain ⟨q,le,h⟩ := ih (by omega) (by omega) (fun i x y => on i x (by omega))
    have q3 : q ≤ 3 := by
      rcases h with rfl|⟨c,_,x,y⟩
      · omega
      by_contra! big
      have := Nat.mul_le_mul_right (lowN j.s) (by omega : 3 ≤ q-1)
      omega
    by_cases same : j.A.h (pt j z 0) (date a (n+1)) = j.A.h (pt j z 0) (date a n)
    · refine ⟨q,?_,h.imp id fun ⟨c,x,y,w⟩ => ⟨c,x,y,by omega⟩⟩
      have : rowAge j z a 0 (n+1) = rowAge j z a 0 n := by unfold rowAge; rw [same]
      omega
    have sw := next_date same
    have cn := on n mn (by omega)
    have st := edge_walk S nN cn (on (n+1) (by omega) le_rfl) (by omega)
    refine ⟨q+1,by omega,.inr ⟨n+1,sw,?_,le_rfl⟩⟩
    rcases h with rfl|⟨c,x,y,w⟩
    · simp only [zero_add,Nat.sub_self,Nat.zero_mul]; omega
    · have live : (j.A.F (j.A.h (pt j z 0) (date a n))).kind.live := by
        rw [show (j.A.F _).kind = .member from cn.1]; trivial
      have far := S.spaced nN w x sw live
      rcases Nat.eq_zero_or_pos q with rfl|q0
      · simp only [zero_add,Nat.sub_self,Nat.zero_mul]; omega
      · obtain ⟨q,rfl⟩ : ∃ r, q = r+1 := ⟨q-1,by omega⟩
        simp only [Nat.add_sub_cancel] at y ⊢
        have : (q+1)*lowN j.s = q*lowN j.s+lowN j.s := by ring
        omega

/-- **The ages of a row of members in two upper dwells.** If the middle clock is at most B at the date m, every clock of the row is at
most B+2Q+3 at every time of the two dwells. -/
theorem two_dwells (C : Clean j z a N) (mN : m+2*highN j.s ≤ N)
    (mem : ∀ t ∈ Set.Icc (date a m) (date a (m+2*highN j.s)), members j.r j.h z t) {B : ℕ}
    (b : (stateRow j.r j.h z (date a m) (j.s.Q/2)).age.val ≤ B) (fit : B+2*j.s.Q+5 < j.s.U) :
    ∀ t ∈ Set.Icc (date a m) (date a (m+2*highN j.s)), ∀ k < j.s.Q, (stateRow j.r j.h z t k).age.val ≤ B+2*j.s.Q+3 := by
  have Q3 := (stages j.s).1
  have S : Ext.Site j (pt j z 0) a N := ext_site (C.rowsites 0 le_rfl (by omega))
  have at' : ∀ i, m ≤ i → i ≤ m+2*highN j.s → members j.r j.h z (date a i) := fun i x y => mem _ ⟨date_le.mpr x,date_le.mpr y⟩
  have on : ∀ i, m ≤ i → i ≤ m+2*highN j.s → claim j z 0 (date a i) := fun i x y =>
    (whole_of_cohort (at' i x y).cohort).claims le_rfl (by omega)
  have ratio : 2*highN j.s ≤ 3*lowN j.s := by
    have := (limits j.s).2.2.2.2
    rw [← high_cast,← low_cast] at this
    exact_mod_cast this
  have e0 : rowAge j z a 0 m ≤ B+j.s.Q := by
    have := pitch_distance (s := j.s) (n := j.s.Q) (at' m le_rfl (by omega)).2.1 (by omega : j.s.Q/2 < j.s.Q) 0 (by omega) (by omega)
      (by omega)
    change rowAge j z a 0 m ≤ (stateRow j.r j.h z (date a m) (j.s.Q/2)).age.val+j.s.Q at this
    omega
  intro t ht k kQ
  obtain ⟨i,mi,ie,_,s⟩ := grid_of (j := j) ht.1 ht.2
  have E : stateRow j.r j.h z t = stateRow j.r j.h z (date a i) := by
    funext k
    unfold stateRow
    rw [show j.h (Nineteen.place j.s z k) t = j.h (Nineteen.place j.s z k) (date a i) from s _]
  rw [E]
  obtain ⟨q,le,h⟩ := edge_slow S mi (ie.trans mN) (by omega) (fun i' x y => on i' x (by omega)) (by omega)
  have q3 : q ≤ 3 := by
    rcases h with rfl|⟨c,_,x,y⟩
    · omega
    by_contra! big
    have := Nat.mul_le_mul_right (lowN j.s) (by omega : 3 ≤ q-1)
    omega
  have := pitch_distance (s := j.s) (n := j.s.Q) (at' i mi ie).2.1 (by omega : 0 < j.s.Q) k kQ (by omega) (by omega)
  change _ ≤ rowAge j z a 0 i+j.s.Q at this
  omega

/-- One R·Q fits below Process. -/
theorem rate_process (s : Level) : s.plan.R*s.Q ≤ s.process :=
  (Nat.mul_le_mul_right s.Q ((Nat.le_mul_of_pos_left _ s.plan.positive).trans
    (Nat.le_mul_of_pos_right _ (Eleven.lengths s.plan (s.n+1)).2.2.1))).trans
    (show s.plan.K*s.plan.R*s.next.P*s.Q ≤ s.process from le_add_self)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The content of the start condition which is used here.** The only place which looks at `openingAge`: the first branch is the
definition 264·age ≤ R·Q, the second its form with a second bound, the third the definition age ≤ Q. The branches which are not taken are neither unused nor unreachable
tactics: each is taken against one of the libraries. -/
theorem opening_rate {lo : Time} (start : openingAge j.r j.h z lo) :
    264*(stateRow j.r j.h z lo (j.s.Q/2)).age.val ≤ j.s.plan.R*j.s.Q := by
  first
  | exact start
  | exact start.1
  | exact (Nat.mul_le_mul_left 264 (show (stateRow j.r j.h z lo (j.s.Q/2)).age.val ≤ j.s.Q from start)).trans
      (Nat.mul_le_mul_right j.s.Q (le_trans (le_trans (by decide : 264 ≤ 9^3*(9+1))
        (Nat.mul_le_mul (Nat.pow_le_pow_left j.s.plan.wide _) (Nat.add_le_add_right j.s.plan.wide _))) j.s.plan.ample))

/-- The price of a vertical trace which leaves e ages out. -/
theorem price_loose (s : Level) {e : ℕ} (k : 132*(e+1)+22 ≤ s.plan.R*s.Q) : loFactor s.plan.R s.n+(delta+1)+p₁*(e+1) ≤ p₁*s.U := by
  have room : 1000 ≤ s.plan.R := by
    refine le_trans ?_ s.plan.ample
    have u := s.plan.wide
    exact le_trans (by decide : 1000 ≤ 9^3*(9+1))
      (Nat.mul_le_mul (Nat.pow_le_pow_left u _) (Nat.add_le_add_right u _))
  have q := (stages s).1
  have g := Nat.mul_le_mul_right s.Q room
  have b := (period_factors s.plan.large s.n).1
  rw [Twelve.elapsed] at b
  change _ + s.plan.R*s.Q = _ at b
  norm_num [p₁,p₀,delta] at b ⊢
  omega

/-- `Stage.duration_margin` with a start which is not low: a vertical run of a member, not frozen, from an age below R·Q/132-Q-2 to the
last Q ages pays the lower dwell of the upper level. -/
theorem duration_loose {x : ℤ} {u v : Time} (run : MemberRun j.A x u v)
    (free : ∀ t ∈ Set.Ico u v, (j.A.F (j.h x t)).frozen.val = 0) (endAt : switch j.h x v)
    (low : 132*((j.A.F (j.h x u)).age.val+j.s.Q+1)+22 ≤ j.s.plan.R*j.s.Q)
    (high : j.s.U ≤ (j.A.F (j.h x v)).age.val+j.s.Q) : u+j.s.next.low ≤ v := by
  obtain ⟨ps,q⟩ := to_switch run free endAt
  obtain ⟨zero,amount⟩ := Tick.total q
  have cost : TraceBudget j.A ⟨x,u⟩ ps ⟨x,v⟩ :=
    ⟨Fifteen.weaken q (fun _ _ k => .inl (.inl k.upright)),(Tick.count q).1.trans (by omega)⟩
  have calendar := full_time j.A cost (Fifteen.weaken q (fun _ _ k => k.dwell))
    (Fifteen.weaken q (fun _ _ k => k.no_transfer))
  have spent := partial_cost j.A j.c.wait q
  rw [zero] at spent
  change ((j.A.F (j.h x v)).age.val:ℤ)-(j.A.F (j.h x u)).age.val ≤ _ at amount
  have enough : loFactor j.s.plan.R j.s.n ≤ ps.length-(delta+1) := by
    have margin := price_loose j.s low
    norm_num [p₁,p₀] at spent margin
    omega
  refine le_trans (add_le_add_right ?_ u) calendar
  change (↑(Eleven.lower j.s.plan.R (j.s.n+1)):Time) ≤ _
  rw [Eleven.lower,mul_comm (Eleven.lower j.s.plan.R j.s.n),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr enough) zero_le

/-- `RimStrip.elapsed` with a loose middle clock at the second dwell. -/
theorem elapsed_loose {lo hi u : Time} (s₀ : j.RimStrip z lo hi (j.s.Q/2)) (room : 400000000 ≤ j.s.plan.R)
    (start : lo+2*j.s.high = u) (paid : lo+(lead j.s:Time)*j.s.high ≤ hi)
    (first : 264*(stateRow j.r j.h z u (j.s.Q/2)).age.val ≤ j.s.plan.R*j.s.Q+264*(2*j.s.Q+3))
    (endAt : ¬j.belowAt z (j.s.Q/2) hi) : u+j.s.next.low ≤ hi := by
  let y := Nineteen.place j.s z (j.s.Q/2)
  let t := EarlyStrip.margin j lo
  have on := Nat.lt_of_succ_lt s₀.inside.2
  have warm : lo+j.s.high ≤ u :=
    (add_le_add le_rfl (by rw [two_mul]; exact le_self_add)).trans start.le
  have low : u ≤ t := start.ge.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2820) zero_le))
  have late : t ≤ hi := le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2820 ≤ lead j.s by unfold lead; omega))
      zero_le)) paid
  have run : MemberRun j.A y u hi :=
    ⟨j.ground,low.trans late,fun v h =>
      ((s₀.rows v ⟨(le_self_add.trans warm).trans h.1,h.2⟩).2.2 _ on).2,
      fun v h => s₀.safe _ on _ ⟨(le_self_add.trans warm).trans h.1,h.2⟩⟩
  have young := j.body_drift (n:=2820) (run.during le_rfl low late)
    (by simpa only [t,EarlyStrip.margin,Nat.cast_ofNat] using
      add_le_add_left (le_self_add.trans warm : lo ≤ u) (2820*j.s.high))
    (fun _ pos => (s₀.before_cut on (warm.trans pos.1) (pos.2.trans late)).2)
  change 264*(j.A.F (j.h y u)).age.val ≤ _ at first
  have Q3 := (stages j.s).1
  have rq := Nat.mul_le_mul_right j.s.Q room
  have initial : 132*((j.A.F (j.h y t)).age.val+j.s.Q+1)+22 ≤ j.s.plan.R*j.s.Q := by omega
  have old : j.s.U ≤ (j.A.F (j.h y hi)).age.val+j.s.Q := le_of_not_gt endAt
  have large := (Ballot.margin j.s room).2
  have rp := rate_process j.s
  have fresh : (j.A.F (j.h y t)).age.val+j.s.Q < j.s.U := by omega
  obtain ⟨v,tv,vb,last,out,_⟩ := firstExit (P:=fun z => (j.A.F z).age.val+j.s.Q < j.s.U)
    (x:=y) j.ground.regular.right j.ground.regular.finite late fresh (not_lt.mpr old)
  have exactDate := le_antisymm vb (le_of_not_gt fun h =>
    out (s₀.low _ ⟨le_self_add.trans tv.le,h⟩))
  subst v
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have cold (w : Time) (pos : w ∈ Set.Ico t hi) : (j.A.F (j.h y w)).frozen.val = 0 :=
    j.thawed_rim s₀.dry s₀.safe (fun _ h => (s₀.rows _ h).cohort)
      (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) high) _) pos.1)
      pos.2.le (j.rim_self on)
      (j.row_resident (s₀.rows _ ⟨le_self_add.trans pos.1,pos.2.le⟩) on)
  exact (add_le_add_left low _).trans (duration_loose (run.during low late le_rfl) cold last initial old)

variable {c T : Time}

/-- `rim_of_clear` for a row of members. -/
theorem rim_of_members (start : 3*j.s.high ≤ c) (mem : ∀ t, t ≤ c → c ≤ t+2*j.s.high → members j.r j.h z t)
    (late : seedAt j.s c ≤ T) (clear : j.clearBand z (leadIn j.s c) T) :
    j.rimClear z (seedAt j.s c) T ∧ j.pitchGuard z (seedAt j.s c) T := by
  have st : seedAt j.s c+2*j.s.high = c := seed_date start
  refine ⟨j.outer_rim (clearBand_mono clear le_self_add le_rfl),j.pitch_dry clear le_rfl late fun t d early => ?_⟩
  exact mem t (early.le.trans st.le) (st.ge.trans (add_le_add_left d.1 _))

/-- **The stretch of a row with a loose start.** The form of `stretch_clear` and `ripens_low` with the date m. -/
theorem open_stretch (room : 400000000 ≤ j.s.plan.R) (C : Clean j z a N) (A : armSites j z a N) (m3 : highN j.s ≤ m)
    (mem : ∀ t, t ≤ date a (m+2*highN j.s) → date a (m+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t)
    (start : openingAge j.r j.h z (date a m))
    (clear : j.clearBand z (leadIn j.s (date a (m+2*highN j.s))) (date a N)) (long : m+ripeN j ≤ N) :
    ∃ hi, Stretch j z (date a m) hi (j.s.Q/2) ∧ date a (m+2*highN j.s) ≤ hi ∧ date a m+(lead j.s:Time)*j.s.high ≤ hi ∧
      hi ≤ date a N ∧ date a (m+2*highN j.s)+j.s.next.low ≤ hi := by
  have H := highN_pos j
  have e2 : date a (m+2*highN j.s) = date a m+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
  have s3 : 3*j.s.high ≤ date a (m+2*highN j.s) := by
    rw [← high_cast]
    unfold date
    exact_mod_cast (by omega : 3*highN j.s ≤ a+(m+2*highN j.s))
  have e : seedAt j.s (date a (m+2*highN j.s)) = date a m := by
    have := seed_date s3
    rw [e2] at this ⊢
    exact add_right_cancel this
  have mN : m+2*highN j.s ≤ N := by unfold ripeN at long; omega
  have young (w : Time) (d : w ∈ Set.Icc (date a m) (date a (m+2*highN j.s))) : members j.r j.h z w :=
    mem w d.2 (e2.le.trans (add_le_add_left d.1 _))
  have rim := rim_of_members s3 mem (by rw [e]; exact date_le.mpr (by omega)) clear
  rw [e] at rim
  have warm : j.warmRow z (date a m) (date a N) := fun t ht early =>
    mem t (early.le.trans e2.ge) (e2.le.trans (add_le_add_left ht.1 _))
  have ripe := ripens C A warm rim.1 rim.2 long
  -- the clocks of the two dwells
  have Q3 := (stages j.s).1
  have rate := opening_rate start
  have rp := rate_process j.s
  have mg := Ballot.margin j.s room
  have ages := two_dwells C mN young (B := j.s.plan.R*j.s.Q/264) (by omega) (by omega)
  have first (w : Time) (d : w ∈ Set.Icc (date a m) (date a (m+2*highN j.s))) : j.openAge z (j.s.Q/2) w := by
    have := ages w d (j.s.Q/2) (by omega)
    unfold openAge
    omega
  have before : date a m ≤ date a (m+2*highN j.s) := date_le.mpr (by omega)
  have one : date a m+j.s.high ≤ date a (m+2*highN j.s) := by
    rw [e2,two_mul,← add_assoc]
    exact le_self_add
  obtain ⟨t,l,r,old,cold⟩ := j.find_high (first _ ⟨le_rfl,before⟩) ripe
  have dt : date a (m+2*highN j.s) ≤ t := le_of_not_gt fun h => old (first t ⟨l.le,h.le⟩).early
  have path : j.RimStrip z (date a m) t (j.s.Q/2) :=
    ⟨Gap15.affordable room,⟨by omega,by omega⟩,fun y loc v lo hi => rim.1 y loc v lo (hi.trans r),
      fun i on v pos => rim.2 i on v ⟨pos.1,pos.2.trans r⟩,
      fun v hit early => young v ⟨hit.1,early.le.trans e2.ge⟩,cold⟩
  have paid := path.reached (one.trans dt) (first _ ⟨le_self_add,one⟩) old
  refine ⟨t,⟨path,room,start,one.trans dt,old⟩,dt,paid,r,elapsed_loose path room e2.symm paid ?_ old⟩
  have := ages _ ⟨before,le_rfl⟩ (j.s.Q/2) (by omega)
  omega

end row

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {a N m : ℕ}

/-- **The outcome of a row with a loose start.** `low_outcome` with the member rows of two upper dwells and `openingAge` at the first
date, in place of the settled low row. -/
theorem open_outcome (C : Clean j z a N) (A : armSites j z a N) (m3 : highN j.s ≤ m)
    (mem : ∀ t, t ≤ date a (m+2*highN j.s) → date a (m+2*highN j.s) ≤ t+2*j.s.high → members j.r j.h z t)
    (start : openingAge j.r j.h z (date a m))
    (clear : j.clearBand z (leadIn j.s (date a (m+2*highN j.s))) (splitEnd j.s (date a N))) (long : m+ripeN j ≤ N) :
    ∃ i ≤ N, date a (m+2*highN j.s)+j.s.next.low ≤ date a i ∧ Stretch j z (date a m) (date a i) (j.s.Q/2) ∧
      date a m+(lead j.s:Time)*j.s.high ≤ date a i ∧
      (Doom.agreed j z (date a i) ∨ ∃ v, date a i < v ∧ v ≤ splitEnd j.s (date a i) ∧ captures j.r j.h z v ∧
        j.U.L.present (fromRow j.r j.h z v)) := by
  have room := Assembly.receiver.room g
  have H := highN_pos j
  have e2 : date a (m+2*highN j.s) = date a m+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
  have clear' := clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N))
  obtain ⟨hi,s,_,paid,hit,up⟩ := open_stretch (room_of_width j.s room) C A m3 mem start clear' long
  obtain ⟨n,hn⟩ := stretch_date s
  have after : date a m ≤ hi := le_self_add.trans paid
  obtain ⟨i,rfl⟩ : ∃ i, n = a+i := by
    refine ⟨n-a,?_⟩
    have : a+m ≤ n := by rw [hn] at after; unfold date at after; exact_mod_cast after
    omega
  obtain rfl : hi = date a i := hn
  have iN : i ≤ N := date_le.mp hit
  refine ⟨i,iN,up,s,paid,?_⟩
  rcases retire_or_keep j s with gone|kept
  · exact .inl gone
  have band : j.clearBand z (date a m) (splitEnd j.s (date a i)) :=
    clearBand_mono clear (by unfold leadIn; rw [e2]; exact tsub_le_iff_right.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 3) zero_le))) (splitEnd_mono j.s hit)
  obtain ⟨v,v1,v2,cap⟩ := postCut s room paid band kept
  have band' : j.clearBand z (date a m) v := clearBand_mono band le_rfl v2
  have clip : Caller.Clip j z (date a m) (date a i) v (j.s.Q/2) :=
    ⟨room,s.strip,paid,s.late,kept,v1.le,.inl v2,j.outer_rim band',untilEnd s band'⟩
  exact .inr ⟨v,v1,v2,cap,speaks j s clip cap⟩

end
end Gacs.Paper.SteadyBirth
