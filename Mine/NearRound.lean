module

public import Finish.Pair
public import Mine.NearThaw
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

/-! The turn near an end of the row. The standing pitch R never comes near the last tick, and inward ages differ by at
most a tick, so the pitches at the end are at most R ticks behind the turn. Counted in heights, the lowest of them is
always free to march, and a lowest pitch steps up within 134 dwells, or 884 at the end cell if an arm of our own hangs on it. After 2R such rounds every pitch has turned. -/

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

/-- An age has turned, or it is late by an amount that n rounds leave open at place k. -/
def paidUp (s : Level) (R n k age : ℕ) : Prop := age+2*s.Q < s.U ∨ 2*(s.U-age)+n+k ≤ 2*R

theorem paid_hold {s : Level} {g h : ℕ} (big : 1000 ≤ s.Q) (more : 4*s.Q < s.U)
    (place : g+4*s.Q < s.U ∨ s.U ≤ g+21)
    (rise : h = g ∨ h = g+1 ∨ (g = s.U-1 ∧ h = 0)) (bad : ¬paidUp s R n k h) : ¬paidUp s R n k g := by
  unfold paidUp at *
  omega

theorem paid_back {s : Level} {g h : ℕ} (big : 1000 ≤ s.Q) (more : 4*s.Q < s.U)
    (place : g+4*s.Q < s.U ∨ s.U ≤ g+21)
    (rise : h = g ∨ h = g+1 ∨ (g = s.U-1 ∧ h = 0)) (bad : ¬paidUp s R (n+1) k h) :
    ¬paidUp s R (n+1) k g := by
  unfold paidUp at *
  omega

/-- A pitch the round has not paid yet is a lowest one: its inner neighbour is a tick ahead. -/
theorem paid_inner {s : Level} {g h : ℕ}
    (l : g < s.U) (m : h < s.U) (next : paidUp s R n (k+1) h)
    (bad : ¬paidUp s R (n+1) k g) (two : (g ≤ h ∧ h ≤ g+1) ∨ (h = 0 ∧ g = s.U-1)) :
    (h = g+1 ∧ g < s.U-1) ∨ (g = s.U-1 ∧ h = 0) := by
  unfold paidUp at *
  omega

/-- Its outer neighbour is at the same tick. -/
theorem paid_outer {s : Level} {g h : ℕ} (big : 1000 ≤ s.Q) (more : 4*s.Q < s.U) (narrow : R ≤ 21)
    (l : g < s.U) (paid : paidUp s R n (k+1) g) (prev : paidUp s R n k h)
    (bad : ¬paidUp s R (n+1) (k+1) g) (two : (h ≤ g ∧ g ≤ h+1) ∨ (g = 0 ∧ h = s.U-1)) : h = g := by
  unfold paidUp at *
  omega

/-- While the round is unpaid the age is one number. -/
theorem paid_same {s : Level} {g h : ℕ} (l : g < s.U) (m : h < s.U) (one : paidUp s R n k g) (two : paidUp s R n k h)
    (bad : ¬paidUp s R (n+1) k g) (bad' : ¬paidUp s R (n+1) k h) : h = g := by
  unfold paidUp at *
  omega

theorem paid_late {s : Level} {g : ℕ} (narrow : R ≤ 21) (paid : paidUp s R n k g)
    (bad : ¬paidUp s R (n+1) k g) : s.U ≤ g+21 := by
  unfold paidUp at *
  omega

theorem paid_step {s : Level} {g h : ℕ} (more : 4*s.Q < s.U) (l : g < s.U) (paid : paidUp s R n k g)
    (bad : ¬paidUp s R (n+1) k g) (rise : h = g+1 ∨ (g = s.U-1 ∧ h = 0)) : paidUp s R (n+1) k h := by
  unfold paidUp at *
  omega

namespace Shelf
variable (q : Shelf j x c R a b)
include q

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

/-- One round. -/
theorem round (still : Gacs.Paper.Frontier.Shift.back = 0) (aT : a ≤ T)
    (cold : ∀ u ∈ Set.Icc T b, ∀ k ≤ R, (lip j x c u k).frozen.val = 0)
    (ok : ∀ u ∈ Set.Icc T b, ∀ k ≤ R, paidUp j.s R n k (lip j x c u k).age.on)
    (lo : T+750*j.s.high+tau 266 j.M.P.upper ≤ t) (hi : t ≤ b) (hk : k ≤ R) :
    paidUp j.s R (n+1) k (lip j x c t k).age.on := by
  have big := q.room
  have wide : 4*j.s.Q ≤ j.s.U := le_add_self
  have more : 4*j.s.Q < j.s.U := by
    have := (stages j.s).2
    have : j.s.U = j.s.stop+4*j.s.Q := rfl
    omega
  have narrow := q.narrow
  have Wt : T+750*j.s.high ≤ t := le_self_add.trans lo
  have Tt : T ≤ t := le_self_add.trans Wt
  by_cases edge : k = R
  · subst edge
    have := (q.rim t ⟨aT.trans Tt,hi⟩).1
    exact .inl (by omega)
  have kR : k < R := by omega
  have life := (q.life k (by omega)).during (aT.trans le_self_add) Wt hi
  let good (v : j.L.S) : Prop := paidUp j.s R (n+1) k (j.cell v).2.repair.age.on
  let work (v : j.L.S) : ℕ :=
    if (j.cell v).2.kind = .member ∧ ¬good v then
      cost (j.cell v).2.marchWait+fee (j.cell v).2.repair.doomed else 0
  have done : work (j.h (seatAt j x c k) t) = 0 := by
    refine Fourteen.ready life.run (work:=work) (N:=266)
      (fun _ => by
        unfold work
        split
        · exact le_trans (Nat.add_le_add (cost_le _) (fee_le _)) (by norm_num)
        · exact Nat.zero_le _) ?_ lo
    intro u z Tu ut call
    have Tu' : T ≤ u := le_self_add.trans Tu
    have du : u ∈ Set.Icc T b := ⟨Tu',ut.trans hi⟩
    have da : u ∈ Set.Icc a b := ⟨aT.trans Tu',ut.trans hi⟩
    by_cases fine : (j.cell z).2.kind = .member ∧ ¬good z
    swap
    · left; unfold work; rw [ite_eq_right fine]
    obtain ⟨now,bad⟩ := fine
    have step := j.physical (atTime j.h u) (seatAt j x c k) _ call
    have here : (j.inputAt (seatAt j x c k) u).center.2.kind = .member := life.live u ⟨Tu,ut⟩
    have bare : (Control.cells (j.inputAt (seatAt j x c k) u)).center.frozen.val = 0 := cold u du k hk
    have center₀ : (Control.cells (j.inputAt (seatAt j x c k) u)).center = lip j x c u k := rfl
    have test := (q.life k (by omega)).tests u da
    have paid := ok u du k hk
    have age := q.pair (n:=k) (by omega) da
    have next := ok u du (k+1) (by omega)
    have low := on_lt (lip j x c u k).age
    have low' := on_lt (lip j x c u (k+1)).age
    have rise : (j.cell z).2.repair.age.on = (lip j x c u k).age.on ∨
        (j.cell z).2.repair.age.on = (lip j x c u k).age.on+1 ∨
        ((lip j x c u k).age.on = j.s.U-1 ∧ (j.cell z).2.repair.age.on = 0) := keeps_on still step here now bare
    have place := q.start da (R-k) (by omega)
    rw [show R-(R-k) = k by omega] at place
    have worse : ¬paidUp j.s R (n+1) k (lip j x c u k).age.on :=
      paid_back big more (by omega) rise bad
    right
    have mem : (j.cell (j.h (seatAt j x c k) u)).2.kind = .member := here
    have is : work z = cost (j.cell z).2.marchWait+fee (j.cell z).2.repair.doomed := by
      unfold work; exact ite_eq_left (And.intro now bad)
    have was : work (j.h (seatAt j x c k) u) = cost (j.cell (j.h (seatAt j x c k) u)).2.marchWait+
        fee (j.cell (j.h (seatAt j x c k) u)).2.repair.doomed := by
      unfold work; exact ite_eq_left (And.intro mem worse)
    change work z < work (j.h (seatAt j x c k) u)
    rw [is,was]
    have view (r : Bool) (y : ℤ) (place : Gap15.near j.A (seatAt j x c k) r = y)
        (peer : member j.A y u)
        (hue : (j.A.F (j.A.h (seatAt j x c k) u)).color = (j.A.F (j.A.h y u)).color) :
        (j.inputAt (seatAt j x c k) u).adjacent r = true ∧
          (Control.cells (j.inputAt (seatAt j x c k) u)).side r = atCell j.A ⟨y,u⟩ := by
      obtain ⟨adj,side⟩ := j.contact_on (r:=r) (by rw [place];exact hue) here (by rw [place]; exact peer) test
      rw [place] at side
      exact ⟨adj,congrArg (fun q => q.2.repair.toCell) side⟩
    have vin := view c _ (seat_next (by omega)) ((q.life (k+1) (by omega)).live u da) (q.link u da k (by omega)).2.2.2.1
    have inn := vin.2
    have lead := q.leads (n:=k) (by omega) da
    have latek : j.s.U ≤ (lip j x c u k).age.on+21 := paid_late narrow paid worse
    have mk : (lip j x c u k).kind = .member := here
    have mk' : (lip j x c u (k+1)).kind = .member := (q.life (k+1) (by omega)).live u da
    have pk := q.pos u da k (by omega)
    have pk' := q.pos u da (k+1) (by omega)
    have sk : seat j c k < j.s.Q := seat_lt (by omega)
    have sk' : seat j c (k+1) < j.s.Q := seat_lt (by omega)
    have matched : Matched (lip j x c u k) (lip j x c u (k+1)) c :=
      ⟨⟨mk,le_of_le_of_eq (Int.natCast_nonneg _) pk.symm,
          lt_of_eq_of_lt pk (by exact_mod_cast sk : ((seat j c k : ℕ) : ℤ) < (j.s.Q : ℤ))⟩,
        ⟨mk',le_of_le_of_eq (Int.natCast_nonneg _) pk'.symm,
          lt_of_eq_of_lt pk' (by exact_mod_cast sk' : ((seat j c (k+1) : ℕ) : ℤ) < (j.s.Q : ℤ))⟩,
        lead.2,(link_facts _ _ _ (q.link u da k (by omega))).2.1⟩
    have result : ((j.cell z).2.repair.age.on = (lip j x c u k).age.on ∧
          cost (j.cell z).2.marchWait+fee (j.cell z).2.repair.doomed <
            cost (j.cell (j.h (seatAt j x c k) u)).2.marchWait+
              fee (j.cell (j.h (seatAt j x c k) u)).2.repair.doomed) ∨
        (j.cell z).2.repair.age.on = (lip j x c u k).age.on+1 ∨
        ((lip j x c u k).age.on = j.s.U-1 ∧ (j.cell z).2.repair.age.on = 0) :=
      climb_doom_on still (c:=c) step here now bare
      (show j.s.U-3*j.s.Q < (lip j x c u k).age.on by clear_value good work; omega)
      vin.1
      (by rw [inn,center₀]; exact matched)
      (by
        rw [inn,center₀]
        refine ⟨(q.life (k+1) (by omega)).live u da,lead.2,lead.1,?_⟩
        exact paid_inner low low' next worse age)
      (by
        intro adj link
        rw [center₀] at link ⊢
        cases k with
        | zero =>
          have eq := siteAt (j:=j) (x:=seatAt j x c 0) (u:=u) (r:=!c) adj
          have eq' : (Control.cells (j.inputAt (seatAt j x c 0) u)).side (!c) =
              atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),u⟩ :=
            congrArg (fun q => q.2.repair.toCell) eq
          rw [eq'] at link ⊢
          have flat : ∀ w ∈ Set.Icc T u, (lip j x c w 0).age = (lip j x c u 0).age := by
            intro w hw
            have dw : w ∈ Set.Icc T b := ⟨hw.1,hw.2.trans du.2⟩
            refine on_injective (paid_same low (on_lt (lip j x c w 0).age) paid (ok w dw 0 hk) worse fun fine => ?_)
            exact worse (q.lasts still hk aT cold hw.1 hw.2 du.2 fine)
          rcases q.follow T u aT Tu du.2 (paid_late narrow paid worse) flat link with same|⟨_,last,zero,near⟩
          swap
          · exact .inr ⟨last,.inl ⟨near,(on_still still _).symm.trans zero⟩⟩
          have next := (same_work link (congrArg Fin.val same)).2.1
          refine .inl ⟨?_,congrArg Fin.on same⟩
          have spot := q.pos u da 0 (by omega)
          change |(lip j x c u 0).addr.val-(j.s.Q:ℤ)/2| <
            |(atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),u⟩).addr.val-(j.s.Q:ℤ)/2|
          rw [next,spot,seat_zero]
          cases c
          · simp only [Bool.false_eq_true,ite_false,Bool.not_false,sign,ite_true]
            rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
            omega
          simp only [ite_true,Bool.not_true,sign,Bool.false_eq_true,ite_false]
          rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
          omega
        | succ k =>
          have out := (view (!c) _ (seat_back (by omega)) ((q.life k (by omega)).live u da)
            (Eq.symm (q.link u da k (by omega)).2.2.2.1)).2
          have lead₀ := q.leads (n:=k) (by omega) da
          have two := q.pair (n:=k) (by omega) da
          have prev := ok u du k (by omega)
          rw [out]
          refine .inl ⟨lead₀.1,?_⟩
          exact paid_outer big more narrow low paid prev worse two)
    rcases result with h|h|h
    · exact h.2
    · exact (bad (paid_step more low paid worse (.inl h))).elim
    exact (bad (paid_step more low paid worse (.inr h))).elim
  by_contra no
  have mem : (j.cell (j.h (seatAt j x c k) t)).2.kind = .member := life.live t ⟨Wt,le_rfl⟩
  have old : ¬good (j.h (seatAt j x c k) t) := no
  unfold work at done
  rw [ite_eq_left (And.intro mem old)] at done
  exact absurd done (Nat.ne_of_gt (Nat.lt_of_lt_of_le (cost_pos _) (Nat.le_add_right _ _)))


theorem rounds_paid (still : Gacs.Paper.Frontier.Shift.back = 0) (n : ℕ) : ∀ t, j.pinTime a Twelve.reach+(n:Time)*(750*j.s.high+tau 266 j.M.P.upper) ≤ t → t ≤ b →
    ∀ k ≤ R, paidUp j.s R n k (lip j x c t k).age.on := by
  have narrow := q.narrow
  have base : a ≤ j.pinTime a Twelve.reach := le_self_add
  induction n with
  | zero => exact fun t lo hi k hk => q.first ⟨base.trans (le_self_add.trans lo),hi⟩ hk
  | succ n ih =>
    intro t lo hi k hk
    refine q.round still (T:=j.pinTime a Twelve.reach+(n:Time)*(750*j.s.high+tau 266 j.M.P.upper)) (base.trans le_self_add)
      (fun u hu m hm => q.bald (by omega) (le_self_add.trans hu.1) hu.2)
      (fun u hu m hm => ih u hu.1 hu.2 m hm) (le_trans (le_of_eq ?_) lo) hi hk
    push_cast; ring

/-- After 2814 dwells for the marks and 2034 for every pitch of the block, no pitch of it is in the last ticks. -/
theorem turned (lo : a+2814*j.s.high+(R:Time)*(2034*j.s.high) ≤ t) (hi : t ≤ b) (hk : k ≤ R) :
    (lip j x c t k).age.on+2*j.s.Q < j.s.U := by
  have day : t ∈ Set.Icc a b := ⟨le_self_add.trans (le_self_add.trans lo),hi⟩
  have narrow := q.narrow
  obtain ⟨rim,still|deep⟩ := q.rim t day
  swap
  · have := all_deep (f:=fun n => (lip j x c t n).age.on) (Q:=j.s.Q) (U:=j.s.U)
      (fun n hn => q.pair (n:=n) (by omega) day) rim (lt_of_lt_of_le (by omega) deep) hk
    omega
  have e := q.rounds_paid still (2*R) t (le_trans (le_of_eq ?_) lo) hi k hk
  · have low : (lip j x c t k).age.on < j.s.U := on_lt _
    unfold paidUp at e
    omega
  have m : min Twelve.reach delta = 21 := rfl
  have l : Twelve.reach-delta = 42 := rfl
  unfold pinTime tau
  rw [m,l,show coolTime = 128 by rfl]
  rw [show j.M.P.upper = j.s.high from rfl]
  push_cast; ring
end Shelf
end
end Gacs.Paper.Frontier.Stage.NearTurn
