module

public import Finish.Pair
public import Mine.ArmCatchCut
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

/-! The struck end pitch without the question about a fixed wait. `Ledge` is `Shelf` (`Mine/NearThaw.lean`) without its
field `follow`; the statements about marks, neighbouring ages and what stays paid are those of `Mine/NearThaw.lean` and
`Mine/NearRound.lean`, whose proofs never use `follow`. On a ledge an end cell that is once outside its last 21 ticks,
after the marks are gone, stays outside them (`Ledge.turned_of_once`). So the observation only needs one date in the slot
at which the end cell is not in its last 21 ticks (`EndOnce`), whatever an arm does. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.NearTurn
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Chain
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {c r : Bool} {R k m n : ℕ} {a b t u w T : Time}

/-- `Shelf` without `follow`. -/
structure Ledge (j : Stage p d) (x : ℤ) (c : Bool) (R : ℕ) (a b : Time) : Prop where
  room : 1000 ≤ j.s.Q
  narrow : R ≤ 21
  life : ∀ n < 100, MemberRun j.A (seatAt j x c n) a b
  pos : ∀ w ∈ Set.Icc a b, ∀ n < 100, (lip j x c w n).addr.val = (seat j c n : ℤ)
  link : ∀ w ∈ Set.Icc a b, ∀ n < 99, siblings (lip j x c w n) (lip j x c w (n+1)) c
  quiet : ∀ w ∈ Set.Icc a b, quietEnd j x c w
  rim : ∀ w ∈ Set.Icc a b, (lip j x c w R).age.on+4*j.s.Q < j.s.U ∧
    (Gacs.Paper.Frontier.Shift.back = 0 ∨ 1000 ≤ (lip j x c w R).age.on)

theorem Shelf.ledge (q : Shelf j x c R a b) : Ledge j x c R a b :=
  ⟨q.room,q.narrow,q.life,q.pos,q.link,q.quiet,q.rim⟩

namespace Ledge
variable (q : Ledge j x c R a b)
include q

theorem end_cell (h : t ∈ Set.Icc a b) : endCell (!c) (j.A.F (j.h (seatAt j x c 0) t)).toHead := by
  have big := q.room
  have name := q.pos t h 0 (by omega)
  change (j.A.F (j.h (seatAt j x c 0) t)).addr.val = _ at name
  unfold endCell endAddr
  rw [seat_zero] at name
  have lt : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  rw [Twelve.index,name,Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast lt)]
  cases c
  · change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
    omega
  rfl

theorem sealed_end (h : t ∈ Set.Icc a b) :
    ¬exposed (rows (Control.pulseRead (j.readControl (seatAt j x c 0) t))) (!c) ∧
    ¬receives (rows (Control.pulseRead (j.readControl (seatAt j x c 0) t))) (!c) := by
  have life := (q.life 0 (by omega)).live t h
  have quiet := q.quiet t h
  refine ⟨fun e => ?_,?_⟩
  · exact ((member_exposed _ (!c) (show (rows (Control.pulseRead
      (j.readControl (seatAt j x c 0) t))).center.kind = .member from life)).mp e).2 (q.end_cell h)
  rintro ⟨⟨adj,link⟩,run,dir⟩
  apply quiet
  have adj' : (j.readControl (seatAt j x c 0) t).adjacent (!c) = true := adj
  have eq := siteAt (j:=j) (x:=seatAt j x c 0) adj'
  change siblings (j.markAt (seatAt j x c 0) t).toCell
    (markedData ((j.readControl (seatAt j x c 0) t).side (!c)).2).toCell (!c) at link
  change running (markedData ((j.readControl (seatAt j x c 0) t).side (!c)).2).frozen at run
  change points (markedData ((j.readControl (seatAt j x c 0) t).side (!c)).2).frozen (!c) at dir
  rw [eq] at link run dir
  unfold seatAt at link run dir
  rw [seat_zero] at link run dir
  exact ⟨link,run,dir⟩

theorem inward (on : n < 99) (h : t ∈ Set.Icc a b) : Gap15.neighborsAt j.A (seatAt j x c n) c t := by
  have big := q.room
  have e := q.link t h n on
  unfold Gap15.neighborsAt
  rw [seat_next (by omega)]
  exact e

theorem outward (on : n < 99) (h : t ∈ Set.Icc a b) :
    Gap15.neighborsAt j.A (seatAt j x c (n+1)) (!c) t := by
  have big := q.room
  have e := Thirteen.swap _ _ _ (q.link t h n on)
  unfold Gap15.neighborsAt
  rw [seat_back (by omega)]
  exact e

/-- No pitch near the end is short of support towards the end. -/
theorem kept (on : k ≤ 21) (h : t ∈ Set.Icc (a+86*j.s.high) b) :
    Control.lackSide (j.takenAt (seatAt j x c k) t) ≠ some (!c) := by
  have big := q.room
  let P (_ : ℕ) (y : ℤ) := ∃ i, i ≤ 21 ∧ y = seatAt j x c i
  have back : j.Backed P (!c) a b := by
    rintro m y ⟨i,hi,rfl⟩
    refine ⟨q.life i (by omega),fun v hv => ?_⟩
    cases i with
    | zero => exact .inl (q.end_cell hv)
    | succ i =>
      refine .inr ⟨q.outward (by omega) hv,?_,i,by omega,seat_back (by omega)⟩
      rw [seat_back (by omega)]
      exact (q.life i (by omega)).live v hv
  exact back.enough ⟨k,on,rfl⟩ h.1 h.2

theorem free_out (n : ℕ) (top : n ≤ Twelve.reach) : ∀ w, j.pinTime a n ≤ w → w ≤ b → ∀ k ≤ 21,
    ¬shortPin (!c) n (j.A.F (j.h (seatAt j x c k) w)).frozen := by
  have big := q.room
  have T63 : Twelve.reach = 63 := rfl
  induction n with
  | zero => exact fun _ _ _ _ _ => no_short _ _
  | succ n ih =>
    intro w lo hi k hk
    have first := (pin_first j a n).trans lo
    rw [next_pinTime] at lo
    have start : a ≤ j.pinTime a n := le_self_add
    have mid : j.pinTime a n ≤ w := le_self_add.trans lo
    have warm (wide : ¬n+1 < Twelve.reach) : a+86*j.M.P.upper ≤ j.pinTime a n :=
      j.pinTime_wide a (by omega)
    cases k with
    | zero =>
      by_cases low : n+1 < Twelve.reach
      · refine sealed_dark ((q.life 0 (by omega)).during le_rfl (start.trans mid) hi) ?_
          (fun u hu => q.sealed_end ⟨hu.1,hu.2.trans hi⟩) (.inl low)
        exact first
      refine sealed_dark (a:=a+86*j.M.P.upper) ((q.life 0 (by omega)).during le_self_add ((warm low).trans mid) hi) ?_
        (fun u hu => q.sealed_end ⟨le_self_add.trans hu.1,hu.2.trans hi⟩)
        (.inr fun u hu => q.kept (by omega) ⟨hu.1,hu.2.trans hi⟩)
      refine le_trans ?_ mid
      have w62 : 62 = n := by omega
      subst w62
      unfold pinTime tau
      have m : min 62 delta = 21 := rfl
      rw [m,add_assoc]
      refine add_le_add_right ?_ _
      refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right
        (by norm_num : (216:Time) ≤ 2730) (zero_le : 0 ≤ j.M.P.upper)) (le_trans (le_of_eq ?_) le_self_add))
      · rw [show coolTime = 128 by rfl]; push_cast; ring
      rw [show coolTime = 128 by rfl]; push_cast; ring
    | succ k =>
      apply j.fade ((q.life (k+1) (by omega)).during start mid hi) lo
      · exact fun u hu => q.outward (by omega) ⟨start.trans hu.1,hu.2.trans hi⟩
      · intro u hu
        rw [seat_back (by omega)]
        exact ih (by omega) u hu.1 (hu.2.trans hi) k (by omega)
      · exact fun u hu => ih (by omega) u hu.1 (hu.2.trans hi) (k+1) hk
      by_cases low : n+1 < Twelve.reach
      · exact .inl low
      exact .inr fun u hu => q.kept hk ⟨(warm low).trans hu.1,hu.2.trans hi⟩

/-- Every pitch at the end is free of marks from 2814 dwells on. -/
theorem bald (hk : k ≤ 21) (lo : j.pinTime a Twelve.reach ≤ w) (hi : w ≤ b) :
    (lip j x c w k).frozen.val = 0 := by
  have big := q.room
  have T63 : Twelve.reach = 63 := rfl
  have start : a ≤ w := le_self_add.trans lo
  have inn := j.rear_empty (r:=c) (fun i => seatAt j x c (k+i)) lo
    (fun i l => (q.life (k+i) (by omega)).during le_rfl start hi)
    (fun i l => seat_next (by omega))
    (fun i l u hu => q.inward (by omega) ⟨hu.1,hu.2.trans hi⟩)
  exact Stage.thaw inn (q.free_out _ le_rfl w lo hi k hk)

theorem leads (on : n < 99) (h : t ∈ Set.Icc a b) :
    Thirteen.ahead (lip j x c t (n+1)) (lip j x c t n) ∧
      (lip j x c t (n+1)).addr.val = (lip j x c t n).addr.val+sign c := by
  have big := q.room
  have one := q.pos t h n (by omega)
  have two := q.pos t h (n+1) (by omega)
  change |(lip j x c t (n+1)).addr.val-(j.s.Q:ℤ)/2| < |(lip j x c t n).addr.val-(j.s.Q:ℤ)/2| ∧ _
  rw [one,two]
  cases c
  · simp only [seat,Bool.false_eq_true,ite_false,sign]
    rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega
  simp only [seat,ite_true,sign]
  rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
  omega

/-- The inner of two linked pitches is at the same tick or one ahead. -/
theorem pair (on : n < 99) (h : t ∈ Set.Icc a b) :
    ((lip j x c t n).age.on ≤ (lip j x c t (n+1)).age.on ∧
      (lip j x c t (n+1)).age.on ≤ (lip j x c t n).age.on+1) ∨
    ((lip j x c t (n+1)).age.on = 0 ∧ (lip j x c t n).age.on = j.s.U-1) :=
  pair_on (link_facts _ _ _ (q.link t h n on)).1 (q.leads on h).1

theorem start (h : t ∈ Set.Icc a b) (m : ℕ) (hm : m ≤ R) :
    (lip j x c t (R-m)).age.on+4*j.s.Q < j.s.U ∨ j.s.U ≤ (lip j x c t (R-m)).age.on+m := by
  have big := q.room
  have wide : 4*j.s.Q ≤ j.s.U := le_add_self
  have narrow := q.narrow
  induction m with
  | zero => exact .inl (q.rim t h).1
  | succ m ih =>
    have prev := ih (by omega)
    have two := q.pair (n:=R-(m+1)) (by omega) h
    rw [show R-(m+1)+1 = R-m by omega] at two
    omega

theorem first (h : t ∈ Set.Icc a b) (hk : k ≤ R) : paidUp j.s R 0 k (lip j x c t k).age.on := by
  have e := q.start h (R-k) (by omega)
  rw [show R-(R-k) = k by omega] at e
  unfold paidUp
  omega

/-- What a round has paid stays paid. -/
theorem lasts (still : Gacs.Paper.Frontier.Shift.back = 0) (kR : k ≤ R) (aT : a ≤ T) (cold : ∀ u ∈ Set.Icc T b, ∀ k ≤ R, (lip j x c u k).frozen.val = 0)
    (Tw : T ≤ w) (wt : w ≤ t) (hi : t ≤ b) (paid : paidUp j.s R n k (lip j x c w k).age.on) :
    paidUp j.s R n k (lip j x c t k).age.on := by
  have big := q.room
  have more : 4*j.s.Q < j.s.U := by
    have := (stages j.s).2
    have : j.s.U = j.s.stop+4*j.s.Q := rfl
    omega
  have narrow := q.narrow
  have life := (q.life k (by omega)).during (aT.trans Tw) wt hi
  let P (_ : ℕ) (z : Control.D j.s) : Prop := z.kind = .member ∧ z.repair.frozen.val = 0 ∧
    (z.repair.age.on+4*j.s.Q < j.s.U ∨ j.s.U ≤ z.repair.age.on+21) ∧ paidUp j.s R n k z.repair.age.on
  have place {u} (hu : u ∈ Set.Icc w t) : (lip j x c u k).age.on+4*j.s.Q < j.s.U ∨
      j.s.U ≤ (lip j x c u k).age.on+21 := by
    have e := q.start (t:=u) ⟨(aT.trans Tw).trans hu.1,hu.2.trans hi⟩ (R-k) (by omega)
    rw [show R-(R-k) = k by omega] at e
    omega
  have main : j.fundedAt (seatAt j x c k) w t P := by
    refine pay_calls _ wt (fun u l h => life.tests u ⟨l.le,h⟩)
      ⟨life.live w ⟨le_rfl,wt⟩,cold w ⟨Tw,wt.trans hi⟩ k kR,place ⟨le_rfl,wt⟩,paid⟩
      (fun _ _ q => q.1.trans_ne (by decide)) ?_
    rintro v wv vt _ u _ _ _ follow m _ ⟨mem,bare,spot,ok⟩
    have date : v ∈ Set.Icc w t := ⟨wv.le,vt⟩
    have now : (j.data (seatAt j x c k) v).kind = .member := life.live v date
    refine ⟨now,cold v ⟨Tw.trans wv.le,vt.trans hi⟩ k kR,place date,?_⟩
    have rise : (j.data (seatAt j x c k) v).repair.age.on = (j.data (seatAt j x c k) u).repair.age.on ∨
        (j.data (seatAt j x c k) v).repair.age.on = (j.data (seatAt j x c k) u).repair.age.on+1 ∨
        ((j.data (seatAt j x c k) u).repair.age.on = j.s.U-1 ∧
          (j.data (seatAt j x c k) v).repair.age.on = 0) := keeps_on still follow mem now bare
    by_contra bad
    exact paid_hold big more spot rise bad ok
  obtain ⟨_,_,⟨_,_,_,ok⟩,_⟩ := main
  exact ok

omit q in
/-- The marks are gone 2814 dwells after the ledge begins. -/
theorem cold_date : j.pinTime a Twelve.reach = a+2814*j.s.high := by
  have m : min Twelve.reach delta = 21 := rfl
  have l : Twelve.reach-delta = 42 := rfl
  unfold pinTime tau
  rw [m,l,show coolTime = 128 by rfl]
  rw [show j.M.P.upper = j.s.high from rfl]
  push_cast; ring

/-- Below a standing pitch that is well past the turn of the clocks every pitch is close behind it. -/
theorem climb (h : t ∈ Set.Icc a b) (deep : 1000 ≤ (lip j x c t R).age.on) : ∀ m, m ≤ R →
    1000 ≤ (lip j x c t (R-m)).age.on+m ∧ (lip j x c t (R-m)).age.on ≤ (lip j x c t R).age.on := by
  have narrow := q.narrow
  intro m
  induction m with
  | zero => exact fun _ => ⟨by simpa using deep,by simp⟩
  | succ m ih =>
    intro hm
    have prev := ih (by omega)
    have two := q.pair (n:=R-(m+1)) (by omega) h
    rw [show R-(m+1)+1 = R-m by omega] at two
    omega

/-- An end cell seen once outside its last 21 ticks, after the marks are gone, is outside the last 2Q ticks from then on. -/
theorem turned_of_once (lo : a+2814*j.s.high ≤ w) (wt : w ≤ t) (hi : t ≤ b)
    (once : (lip j x c w 0).age.on+21 < j.s.U) : (lip j x c t 0).age.on+2*j.s.Q < j.s.U := by
  have big := q.room
  have narrow := q.narrow
  have base : a ≤ j.pinTime a Twelve.reach := le_self_add
  have dw : w ∈ Set.Icc a b := ⟨le_self_add.trans lo,wt.trans hi⟩
  have e := q.start dw R le_rfl
  rw [Nat.sub_self] at e
  have paid : paidUp j.s R (2*R) 0 (lip j x c w 0).age.on := .inl (by omega)
  rcases (q.rim t ⟨dw.1.trans wt,hi⟩).2 with still|deep
  swap
  · have top := (q.rim t ⟨dw.1.trans wt,hi⟩).1
    have g := q.climb ⟨dw.1.trans wt,hi⟩ deep R le_rfl
    rw [Nat.sub_self] at g
    omega
  have out := q.lasts still (Nat.zero_le R) base (fun u hu m hm => q.bald (by omega) hu.1 hu.2)
    (le_of_eq_of_le cold_date lo) wt hi paid
  have low : (lip j x c t 0).age.on < j.s.U := on_lt _
  unfold paidUp at out
  omega

/-- While the standing pitch is at tick 21 or later no pitch of the block is in the last ticks: the question about the
end cell only arises in the first 21 ticks of the standing pitch's period. -/
theorem once_of_rim (h : t ∈ Set.Icc a b) (old : 21 ≤ (lip j x c t R).age.on) (hk : k ≤ R) :
    (lip j x c t k).age.on+21 < j.s.U := by
  have big := q.room
  have narrow := q.narrow
  have rim := (q.rim t h).1
  have step : ∀ m, m ≤ R → 21 ≤ (lip j x c t (R-m)).age.on+m ∧
      (lip j x c t (R-m)).age.on ≤ (lip j x c t R).age.on := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨by simpa using old,by simp⟩
    | succ m ih =>
      intro hm
      have prev := ih (by omega)
      have two := q.pair (n:=R-(m+1)) (by omega) h
      rw [show R-(m+1)+1 = R-m by omega] at two
      omega
  have e := step (R-k) (by omega)
  rw [show R-(R-k) = k by omega] at e
  omega
end Ledge
end
end Gacs.Paper.Frontier.Stage.NearTurn

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 NearTurn
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x o : ℤ} {c : Bool} {i m n k : ℕ}
  {a b t u v w : Time} {r : Rims j.s}

/-- Where the opening reaches an end, the end cell is at some date of the stretch outside its last 21 ticks. Nothing is
said about how long it waits at a tick or about any cell outside the row. -/
def EndOnce (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∀ c : Bool, (if c then r.L = 0 else r.R = j.s.Q) → ∃ w ∈ Set.Icc a b, (lip j o c w 0).age.on+21 < j.s.U

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- `NearHeld.shelf` without `EndFollow`. -/
theorem NearHeld.ledge (g : e.NearHeld r a (slot j v n)) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (short : r.length ≤ 21) (index : n < 1000)
    (tip : if c then r.L = 0 else r.R = j.s.Q) :
    Ledge j e.y c r.length (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r) := by
  have big := q.core.size
  obtain ⟨later,last⟩ := near_dates (j:=j) (r:=r) v index
  have vu : v ≤ slot j v n := le_self_add.trans later
  have ends := r.inside
  have order := r.le
  have open' : purged j.A (slot j v n) ≤ purged j.A (slot j v n)+349*j.s.high := le_self_add
  have clip : j.observeAt (slot j v n) r ≤ j.warmEnd (slot j v n) r := by rw [←observe_end]; exact le_self_add
  have room : purged j.A (slot j v n)+349*j.s.high ≤ j.warmEnd (slot j v n) r :=
    (le_self_add.trans (near_split (j:=j) (u:=slot j v n) len)).trans clip
  have lo : a ≤ purged j.A (slot j v n) := le_self_add.trans (q.land.near.le.trans
    (q.land.drySide.le.trans (vu.trans le_self_add)))
  have safe := watch_attempt q.hit q.room vu last
  have wide : 1000 ≤ j.s.Q := by omega
  unfold Rims.length at len short ⊢
  have bond {t} (ht : t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r)) {m}
      (hm : m+1 < j.s.Q) (near : m ≤ 20 ∨ j.s.Q ≤ m+22 ∨ m+1 < r.L ∨ r.R ≤ m) : joint j.A e.y t m := by
    by_cases out : m+1 < r.L ∨ r.R ≤ m
    · exact q.near_joint f cover hm out ⟨lo.trans (open'.trans ht.1),ht.2.trans (last.trans q.room.le)⟩
        (fun n o w y => g.outside n o w ⟨y.1,y.2.trans ht.2⟩)
    obtain ⟨w,hw,meet⟩ := g.meets safe room hm (by omega)
    exact g.full.lock f hm hw.1 (hw.2.trans ht.1) ht.2 meet
  refine ⟨wide,short,fun m hm => (g.full _ (seat_lt (by omega))).during open' room le_rfl,
    fun w hw m hm => (g.placed ⟨open'.trans hw.1,hw.2⟩ (seat_lt (by omega))).2,fun w hw m hm => ?_,
    fun w hw => g.quiet_end q f index c ⟨open'.trans hw.1,hw.2⟩,
    fun w hw => ?_⟩
  · cases c
    · simp only [Bool.false_eq_true,ite_false] at tip
      have e' := bond hw (m:=j.s.Q-1-(m+1)) (by omega) (by omega)
      unfold joint at e'
      rw [show j.s.Q-1-(m+1)+1 = j.s.Q-1-m by omega] at e'
      exact Thirteen.swap _ _ true e'
    simp only [ite_true] at tip
    exact bond hw (m:=m) (by omega) (by omega)
  have out : flank (j:=j) r (NearTurn.seat j c (r.R-r.L)) := by
    cases c
    · simp only [Bool.false_eq_true,ite_false] at tip
      simp only [NearTurn.seat,Bool.false_eq_true,ite_false]
      exact ⟨by omega,by omega⟩
    simp only [ite_true] at tip
    simp only [NearTurn.seat,ite_true]
    exact ⟨by omega,by omega⟩
  exact q.near_ages cover out ⟨lo.trans (open'.trans hw.1),hw.2.trans (last.trans q.room.le)⟩ (hw.2.trans last)
    (fun n o w y => g.outside n o w ⟨y.1,y.2.trans hw.2⟩)

/-- The struck end pitch has turned when the row is observed, if it is once outside its last 21 ticks between the end of
the marks and the observation. -/
theorem NearHeld.end_turned_of_once (g : e.NearHeld r a (slot j v n)) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (short : r.length ≤ 21) (index : n < 1000)
    (once : j.EndOnce e.y r (purged j.A (slot j v n)+3163*j.s.high) (j.observeAt (slot j v n) r)) :
    j.EndTurned e.y r (j.observeAt (slot j v n) r) (j.warmEnd (slot j v n) r) := by
  have big := q.core.size
  intro t ht k on out kl kr
  have use (c : Bool) (tip : if c then r.L = 0 else r.R = j.s.Q) (e₀ : NearTurn.seat j c 0 = k) :
      (Seventeen.row j.A e.y t k).age.on+j.s.Q/2+1 < j.s.U := by
    obtain ⟨w,hw,far⟩ := once c tip
    have sum : purged j.A (slot j v n)+349*j.s.high+2814*j.s.high = purged j.A (slot j v n)+3163*j.s.high := by ring
    have h := (g.ledge q f cover len short index tip).turned_of_once (le_of_eq_of_le sum hw.1) (hw.2.trans ht.1)
      ht.2.le far
    unfold NearTurn.lip at h
    rw [e₀] at h
    omega
  have inside := r.inside
  rcases out with zero|top
  · exact use true (by simp only [ite_true]; omega) (by simp [NearTurn.seat]; omega)
  exact use false (by simp only [Bool.false_eq_true,ite_false]; omega) (by simp [NearTurn.seat]; omega)

/-- `EndOnce` asks no more than `EndTurned` at the observation, so no more than `EndFollow` on a held slot. -/
theorem end_once_of_turned (len : 1 ≤ r.length)
    (turned : j.EndTurned e.y r (j.observeAt (slot j v n) r) (j.warmEnd (slot j v n) r)) :
    j.EndOnce e.y r (purged j.A (slot j v n)+3163*j.s.high) (j.observeAt (slot j v n) r) := by
  intro c tip
  have size := (stages j.s).1
  have inside := r.inside
  have order := r.le
  have len' := len
  unfold Rims.length at len'
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have split : purged j.A (slot j v n)+3163*j.s.high ≤ j.observeAt (slot j v n) r := by
    refine le_trans ?_ (near_split (j:=j) (u:=slot j v n) len)
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have before : j.observeAt (slot j v n) r < j.warmEnd (slot j v n) r := by
    rw [←observe_end]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) pos)
  refine ⟨j.observeAt (slot j v n) r,⟨split,le_rfl⟩,?_⟩
  have h := turned (j.observeAt (slot j v n) r) ⟨le_rfl,before⟩ (NearTurn.seat j c 0)
    (seat_lt (j:=j) (c:=c) (n:=0) (by omega))
    (by cases c <;> simp [NearTurn.seat,outer]; omega)
    (by cases c <;> simp [NearTurn.seat] at tip ⊢ <;> omega)
    (by cases c <;> simp [NearTurn.seat] at tip ⊢ <;> omega)
  change (Seventeen.row j.A e.y (j.observeAt (slot j v n) r) (NearTurn.seat j c 0)).age.on+21 < j.s.U
  omega

theorem NearHeld.end_once_of_follow (g : e.NearHeld r a (slot j v n)) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (short : r.length ≤ 21) (index : n < 1000)
    (bare : j.EndFollow e.y r (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r)) :
    j.EndOnce e.y r (purged j.A (slot j v n)+3163*j.s.high) (j.observeAt (slot j v n) r) :=
  end_once_of_turned len (g.end_turned q f cover len short index bare)

/-- `EndOnce` holds on a held slot whenever the standing pitch next to the block is seen at tick 21 or later. So it is
open only while that pitch is in the first 21 ticks of its period for the whole stretch. -/
theorem NearHeld.end_once_of_rim (g : e.NearHeld r a (slot j v n)) (q : e.Urgent i v a b) (f : funded j.s)
    (cover : e.nearClear r) (len : 1 ≤ r.length) (short : r.length ≤ 21) (index : n < 1000)
    (old : ∀ c : Bool, (if c then r.L = 0 else r.R = j.s.Q) →
      ∃ w ∈ Set.Icc (purged j.A (slot j v n)+3163*j.s.high) (j.observeAt (slot j v n) r),
        21 ≤ (NearTurn.lip j e.y c w r.length).age.on) :
    j.EndOnce e.y r (purged j.A (slot j v n)+3163*j.s.high) (j.observeAt (slot j v n) r) := by
  intro c tip
  obtain ⟨w,hw,far⟩ := old c tip
  have clip : j.observeAt (slot j v n) r ≤ j.warmEnd (slot j v n) r := by rw [←observe_end]; exact le_self_add
  have lo : purged j.A (slot j v n)+349*j.s.high ≤ w := by
    refine le_trans ?_ hw.1
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact ⟨w,hw,(g.ledge q f cover len short index tip).once_of_rim ⟨lo,hw.2.trans clip⟩ far (Nat.zero_le _)⟩
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.NearHeld.end_once_of_rim
#print axioms Gacs.Paper.Frontier.Stage.NearTurn.Ledge.turned_of_once
#print axioms Gacs.Paper.Frontier.Stage.NearTurn.Ledge.once_of_rim
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.NearHeld.ledge
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.NearHeld.end_turned_of_once
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.end_once_of_turned
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.NearHeld.end_once_of_follow
