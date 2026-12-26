module

public import Release22.Pin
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

/-! The end shelf has width 105. The physical mark radius is still 63,
the support threshold is still 21 and the mark cost is still 2814. -/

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

structure Ledge105 (j : Stage p d) (x : ℤ) (c : Bool) (R : ℕ) (a b : Time) : Prop where
  room : 1000 ≤ j.s.Q
  narrow : R ≤ 105
  life : ∀ n < 170, MemberRun j.A (seatAt j x c n) a b
  pos : ∀ w ∈ Set.Icc a b, ∀ n < 170, (lip j x c w n).addr.val = (seat j c n : ℤ)
  link : ∀ w ∈ Set.Icc a b, ∀ n < 169, siblings (lip j x c w n) (lip j x c w (n+1)) c
  quiet : ∀ w ∈ Set.Icc a b, quietEnd j x c w
  rim : ∀ w ∈ Set.Icc a b, (lip j x c w R).age.on+4*j.s.Q < j.s.U ∧
    (Gacs.Paper.Frontier.Shift.back = 0 ∨ 1000 ≤ (lip j x c w R).age.on)

theorem paid_hold105 {s : Level} {g h : ℕ} (big : 1000 ≤ s.Q) (more : 4*s.Q < s.U)
    (place : g+4*s.Q < s.U ∨ s.U ≤ g+105)
    (rise : h = g ∨ h = g+1 ∨ (g = s.U-1 ∧ h = 0)) (bad : ¬paidUp s R n k h) : ¬paidUp s R n k g := by
  unfold paidUp at *
  omega

theorem paid_back105 {s : Level} {g h : ℕ} (big : 1000 ≤ s.Q) (more : 4*s.Q < s.U)
    (place : g+4*s.Q < s.U ∨ s.U ≤ g+105)
    (rise : h = g ∨ h = g+1 ∨ (g = s.U-1 ∧ h = 0)) (bad : ¬paidUp s R (n+1) k h) :
    ¬paidUp s R (n+1) k g := by
  unfold paidUp at *
  omega

/-- Its outer neighbour is at the same tick. -/
theorem paid_outer105 {s : Level} {g h : ℕ} (big : 1000 ≤ s.Q) (more : 4*s.Q < s.U) (narrow : R ≤ 105)
    (l : g < s.U) (paid : paidUp s R n (k+1) g) (prev : paidUp s R n k h)
    (bad : ¬paidUp s R (n+1) (k+1) g) (two : (h ≤ g ∧ g ≤ h+1) ∨ (g = 0 ∧ h = s.U-1)) : h = g := by
  unfold paidUp at *
  omega

theorem paid_late105 {s : Level} {g : ℕ} (narrow : R ≤ 105) (paid : paidUp s R n k g)
    (bad : ¬paidUp s R (n+1) k g) : s.U ≤ g+105 := by
  unfold paidUp at *
  omega

section
/-- The three links an end cell in the last 105 ticks can have to the pitch outside it. -/
theorem end_link105 {s : Level} {x y : Cell s} {c : Bool} (turn : Shift.back = 0 ∨ Shift.late s)
    (h : siblings x y (!c))
    (place : x.addr.val = ((if c then 0 else s.Q-1 : ℕ) : ℤ)) (late : s.U ≤ x.age.on+105) :
    y.age = x.age ∨ (sameWork x y (!c) ∧ y.age.on+1 = x.age.on) ∨
      (c = true ∧ x.age.on = s.U-1 ∧ y.age.on = 0 ∧ Thirteen.ahead y x) := by
  have size := (stages s).1
  have wide : 4*s.Q ≤ s.U := le_add_self
  rcases h.2.2.1 with w|w
  · have next := w.2.1
    have far : ¬Thirteen.ahead y x := by
      intro bad
      change |y.addr.val-(s.Q:ℤ)/2| < |x.addr.val-(s.Q:ℤ)/2| at bad
      cases c
      · simp only [Bool.false_eq_true,ite_false,Bool.not_false,sign,ite_true] at place next
        rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)] at bad
        omega
      simp only [ite_true,Bool.not_true,sign,Bool.false_eq_true,ite_false] at place next
      rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)] at bad
      omega
    rcases w.1 with ⟨_,l⟩|⟨g,_⟩
    · unfold Thirteen.layer at l
      by_cases e : y.age.val = x.age.val
      · exact .inl (Fin.ext e)
      exact .inr (.inl ⟨w,(reading_step (show x.age.val = y.age.val+1 by omega) (by omega)).symm⟩)
    exact (far g).elim
  rcases w.crossing with ⟨_,a,_⟩|⟨g,a,b⟩
  · rcases turn with still|l
    · have := on_still still x.age
      omega
    have e : x.age.on = s.U-1-s.process := by
      have l' : Shift.back = s.U-1-s.process := l
      rw [on_mod,a,l',Nat.zero_add,Nat.mod_eq_of_lt (by have := Fifteen.long_age s; omega)]
    have := decision_room s
    omega
  cases c
  · have addr := w.address
    have lt := (Twelve.located 0 y.toHead).1
    unfold Twelve.innerAddr at lt
    simp only [Bool.false_eq_true,ite_false] at place
    simp only [Bool.not_false,sign,ite_true] at addr
    have ix : Twelve.index x.toHead = (s.Q:ℤ)-1 := by
      rw [Twelve.index,place,Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [ix] at addr
    omega
  rcases turn with still|l
  · exact .inr (.inr ⟨rfl,(on_still still _).trans b,(on_still still _).trans a,g⟩)
  have := last_reading l b
  have := decision_room s
  omega

end

theorem choices105 (still : Gacs.Paper.Frontier.Shift.back = 0) {s : Level} {x y : Cell s} {c : Bool} (legal : Twelve.legal y.toHead)
    (here : x.kind = .member) (link : siblings x y (!c))
    (place : x.addr.val = ((if c then 0 else s.Q-1 : ℕ) : ℤ))
    (edge : endCell (!c) x.toHead) (late : s.U ≤ x.age.on+105) :
    y.age = x.age ∨ (x.age.on = s.U-1 ∧ Control.acceptsCut x y) ∨ EndPermit x y (!c) := by
  rcases end_link105 (.inl still) link place late with h|⟨w,h⟩|⟨_,last,zero,lead⟩
  · exact .inl h
  · exact .inr (.inr ⟨here,edge,(end_arm legal here place link w).2.1,
      by rw [←on_still still x.age]; exact late,by rw [←on_still still y.age,←on_still still x.age]; exact h⟩)
  exact .inr (.inl ⟨last,.inl ⟨lead,(on_still still _).symm.trans zero⟩⟩)

namespace Ledge105
variable (q : Ledge105 j x c R a b)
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

theorem inward (on : n < 169) (h : t ∈ Set.Icc a b) : Gap15.neighborsAt j.A (seatAt j x c n) c t := by
  have big := q.room
  have e := q.link t h n on
  unfold Gap15.neighborsAt
  rw [seat_next (by omega)]
  exact e

theorem outward (on : n < 169) (h : t ∈ Set.Icc a b) :
    Gap15.neighborsAt j.A (seatAt j x c (n+1)) (!c) t := by
  have big := q.room
  have e := Thirteen.swap _ _ _ (q.link t h n on)
  unfold Gap15.neighborsAt
  rw [seat_back (by omega)]
  exact e

/-- No pitch near the end is short of support towards the end. -/
theorem kept (on : k ≤ 105) (h : t ∈ Set.Icc (a+86*j.s.high) b) :
    Control.lackSide (j.takenAt (seatAt j x c k) t) ≠ some (!c) := by
  have big := q.room
  let P (_ : ℕ) (y : ℤ) := ∃ i, i ≤ 105 ∧ y = seatAt j x c i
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

theorem free_out (n : ℕ) (top : n ≤ Twelve.reach) : ∀ w, j.pinTime a n ≤ w → w ≤ b → ∀ k ≤ 105,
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
theorem bald (hk : k ≤ 105) (lo : j.pinTime a Twelve.reach ≤ w) (hi : w ≤ b) :
    (lip j x c w k).frozen.val = 0 := by
  have big := q.room
  have T63 : Twelve.reach = 63 := rfl
  have start : a ≤ w := le_self_add.trans lo
  have inn := j.rear_empty (r:=c) (fun i => seatAt j x c (k+i)) lo
    (fun i l => (q.life (k+i) (by omega)).during le_rfl start hi)
    (fun i l => seat_next (by omega))
    (fun i l u hu => q.inward (by omega) ⟨hu.1,hu.2.trans hi⟩)
  exact Stage.thaw inn (q.free_out _ le_rfl w lo hi k hk)

theorem leads (on : n < 169) (h : t ∈ Set.Icc a b) :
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
theorem pair (on : n < 169) (h : t ∈ Set.Icc a b) :
    ((lip j x c t n).age.on ≤ (lip j x c t (n+1)).age.on ∧
      (lip j x c t (n+1)).age.on ≤ (lip j x c t n).age.on+1) ∨
    ((lip j x c t (n+1)).age.on = 0 ∧ (lip j x c t n).age.on = j.s.U-1) := by
  exact Gacs.Paper.Frontier.pair_on (link_facts _ _ _ (q.link t h n on)).1 (q.leads on h).1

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
    (z.repair.age.on+4*j.s.Q < j.s.U ∨ j.s.U ≤ z.repair.age.on+105) ∧ paidUp j.s R n k z.repair.age.on
  have place {u} (hu : u ∈ Set.Icc w t) : (lip j x c u k).age.on+4*j.s.Q < j.s.U ∨
      j.s.U ≤ (lip j x c u k).age.on+105 := by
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
    exact paid_hold105 big more spot rise bad ok
  obtain ⟨_,_,⟨_,_,_,ok⟩,_⟩ := main
  exact ok

end Ledge105
end
end Gacs.Paper.Frontier.Stage.NearTurn
