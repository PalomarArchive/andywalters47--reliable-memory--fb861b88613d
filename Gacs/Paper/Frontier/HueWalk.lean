module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.HueBand
public import Gacs.Paper.Frontier.HueWide
public import Gacs.Paper.Gap15.StepOut

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

/-! §17.2. Walk back in time from one member: inward one pitch at a time to the edge of the centre, then outward in blocks
of 32. Every outer-sector pitch of the body gets its own earlier member. No row, color or capture is used. -/
namespace Chain
namespace Seen

/-- What is needed of a body over an interval in which all of its members are young. -/
structure Field (j : MachineStage g) (o : ℤ) (a t : Time) : Prop where
  dry : Coverage (g:=g) j o a t
  floor : 4*j.s.high ≤ a
  spent : Spent (g:=g) j o a t
  paid : ∀ v ∈ Set.Icc a t, ∀ x, belonging j.A o x v → j.PaidExit x v

namespace Field
variable (W : Field (g:=g) j o a t)
include W

theorem tested (start : a ≤ u) (length : u ≤ v) (done : v ≤ t) :
    j.watchedRow o u v := by
  intro m site
  have floor := W.floor.trans start
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans floor,?_⟩
  intro y near z h l
  have test := W.dry.front (start.trans (le_max_left u z))
    (max_le (length.trans done) (l.trans done)) (floor.trans (le_max_left u z)) le_self_add m site
  exact test.test y near z (max_lt h (lt_add_of_pos_right z (mul_pos (by norm_num)
    (j.M.P.pos.trans_le j.M.P.ordered)))) (le_max_right _ _)

theorem zone (area : sector j.s o y D) (au : a ≤ u) (uv : u ≤ v)
    (stop : v ≤ t) (span : v ≤ u+11000000000*j.s.high) :
    Zone (g:=g) j o y D u v := by
  obtain ⟨k,ok,place⟩ := locatedSite (i:=0) area (by decide)
  change (Locus.ray j.s y D).place 0 = _ at place
  rw [ray_zero] at place
  constructor
  · rw [place] at area ⊢
    exact surveyOfCoverage W.dry W.floor W.spent ok area au uv stop span
  · intro i hi
    obtain ⟨m,good,atM⟩ := locatedSite area hi
    rw [atM]
    exact W.tested au uv stop _ good
  exact fun _ _ z h => W.paid z ⟨au.trans h.1,h.2.trans stop⟩ _

/-- A member either was there long enough to meet its inward neighbor, or was made by it. -/
theorem stepIn (area : sector j.s o y D) (au : a ≤ u) (last : v ≤ t)
    (room : u+4000000*j.s.high ≤ v) (here : belonging j.A o y v) :
    ∃ c, u ≤ c ∧ c ≤ v ∧ belonging j.A o (site j y D 1) c := by
  obtain ⟨q,eq⟩ := exists_add_of_le (show 4000000*j.s.high ≤ v from le_add_self.trans room)
  let l := q
  have sum : l+4000000*j.s.high = v := by unfold l;rw [eq,add_comm]
  have ul : u ≤ l := le_of_add_le_add_right (room.trans sum.ge)
  have lv : l ≤ v := le_self_add.trans sum.le
  have R := W.zone area (au.trans ul) lv last
    (sum.ge.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  have law := j.protocol (Sprout.funds j)
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have warm : beginRim j.s l+3200500*j.s.high ≤ v := by
    rw [←sum]
    unfold beginRim
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bv : beginRim j.s l ≤ v := le_self_add.trans warm
  have here' : belonging j.A o ((Locus.ray j.s y D).place 0) v := by rwa [ray_zero]
  obtain ⟨k,heir⟩ := R.tests.classify law j.clearClock j.orders (i:=0) (by decide)
    ((geared j.s l).trans_le bv) le_rfl here'
  cases heir with
  | old _ _ whole =>
    obtain ⟨c,lc,cv,m,_⟩ := R.meeting (i:=0) (by decide) le_rfl warm le_rfl
      (fun z h => R.tests.oldMember law (by decide) h.1 h.2 le_rfl here' whole)
    exact ⟨c,ul.trans (le_self_add.trans (le_self_add.trans lc)),cv.trans warm,m⟩
  | @child _ _ _ r z gift _ _ _ parent =>
    exact ⟨r,ul.trans (le_self_add.trans parent.current.1.le),
      gift.prior.le.trans gift.latest,parent.current.2⟩

/-- From any pitch of an outer sector to the pitch at the edge of the centre. -/
theorem walkIn (n : ℕ) (m : ℕ) (fit : m+n < j.s.Q)
    (area : ∀ i < n, sector j.s o (pitch j o (edge j.s D (m+i))) D)
    (au : a ≤ u) (last : v ≤ t) (room : u+(n:Time)*(4000000*j.s.high) ≤ v)
    (here : belonging j.A o (pitch j o (edge j.s D m)) v) :
    ∃ c, u ≤ c ∧ c ≤ v ∧ belonging j.A o (pitch j o (edge j.s D (m+n))) c := by
  induction n generalizing m v with
  | zero => exact ⟨v,by simpa using room,le_rfl,by simpa using here⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at room
    obtain ⟨c,uc,cv,at'⟩ := W.stepIn (area 0 (by omega)) (au.trans le_self_add) last room here
    rw [Nat.add_zero,nextEdge (by omega)] at at'
    obtain ⟨r,ur,rc,mem⟩ := ih (m+1) (by omega)
      (fun i hi => by have := area (i+1) (by omega);rwa [show m+1+i = m+(i+1) by omega])
      (cv.trans last) uc at'
    exact ⟨r,ur,rc.trans cv,by rwa [show m+(n+1) = m+1+n by omega]⟩

theorem slices {k : ℕ} (site : k < j.s.Q) (side : sector j.s o (pitch j o k) D) :
    Slices j.A o (pitch j o k) D a t :=
  surveyOfCoverage W.dry W.floor W.spent site side

omit W in
theorem ray_edge (D : Bool) (l : m+n < j.s.Q) :
    (Locus.ray j.s (pitch j o (edge j.s D m)) D).place n = pitch j o (edge j.s D (m+n)) := by
  cases D <;> simp [Locus.ray,pitch,Nineteen.place,edge,sign,
    Nat.cast_sub (by omega : m+n ≤ j.s.Q-1),Nat.cast_sub (by omega : m ≤ j.s.Q-1),
    Nat.cast_sub (by omega : 1 ≤ j.s.Q)] <;> ring

omit W in
/-- One block of at most 32 pitches outward. -/
theorem block {y : ℤ} {k : ℕ} (h : Slices j.A o y D a t) (low : k ≤ 32) (au : a ≤ u) (last : v ≤ t)
    (room : u+11000000000*j.s.high ≤ v)
    (here : belonging j.A o ((Locus.ray j.s y D).place k) v) :
    ∃ c, u ≤ c ∧ c ≤ v ∧ belonging j.A o y c := by
  let c := v-11000000000*j.s.high
  have l : u ≤ c := le_tsub_of_add_le_right room
  have e : c+11000000000*j.s.high = v := tsub_add_cancel_of_le (le_add_self.trans room)
  have charge := j.slice_bound (Sprout.funds j)
    (h (au.trans l) (tsub_le_self : c ≤ v) last e.ge) low here
  have fee : (tariff k:ℝ)*j.s.high ≤ ((9400000000:ℕ):ℝ)*j.s.high := by
    refine mul_le_mul_of_nonneg_right ?_ (NNReal.coe_nonneg _)
    exact_mod_cast (by unfold tariff;split <;> norm_num : tariff k ≤ 9400000000)
  obtain ⟨r,f,q,z⟩ := member_date (k:=9400000000) (i:=11000000000)
    (charge.trans (ENNReal.ofReal_le_ofReal fee)) (by decide) (by simpa using e.le)
  exact ⟨r,l.trans f.le,q.trans (by simpa using e.le),z⟩

/-- Outward in blocks of at most 32 pitches. -/
theorem walkOut (q : ℕ) (m : ℕ) (fit : m+q < j.s.Q)
    (area : ∀ i ≤ q, sector j.s o (pitch j o (edge j.s D (m+i))) D)
    (au : a ≤ u) (last : v ≤ t)
    (room : u+((q/32+1:ℕ):Time)*(11000000000*j.s.high) ≤ v)
    (here : belonging j.A o (pitch j o (edge j.s D (m+q))) v) :
    ∃ c, u ≤ c ∧ c ≤ v ∧ belonging j.A o (pitch j o (edge j.s D m)) c := by
  induction q using Nat.strong_induction_on generalizing v with
  | _ q ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at room
    by_cases small : q ≤ 32
    · refine block (W.slices (edgeInside j.s (by omega) D) (area 0 (by omega))) small au last
        ((add_le_add_left le_self_add _).trans room) ?_
      rw [ray_edge D fit]
      exact here
    have e : m+(q-32)+32 = m+q := by omega
    obtain ⟨c,uc,cv,at'⟩ := block
      (W.slices (edgeInside j.s (by omega) D) (area (q-32) (by omega))) (le_refl 32)
      (au.trans le_self_add) last room (by rw [ray_edge D (by omega),e];exact here)
    have count : (q-32)/32+1 = q/32 := by omega
    obtain ⟨r,ur,rc,mem⟩ := ih (q-32) (by omega) (by omega) (fun i hi => area i (by omega))
      (cv.trans last) (by rw [count];exact uc) at'
    exact ⟨r,ur,rc.trans cv,mem⟩

omit W in
theorem top (j : MachineStage g) (o : ℤ) (D : Bool) : ∃ n < j.s.Q, ∀ m < j.s.Q,
    (sector j.s o (pitch j o (edge j.s D m)) D ↔ m ≤ n) := by
  have size := reach_modulus j.s
  cases D
  · refine ⟨j.s.Q-1-200-(Twelve.center j.s).toNat,by omega,fun m on => ?_⟩
    rw [sectorIndex on]
    simp only [Bool.false_eq_true,ite_false]
    unfold Twelve.center
    omega
  refine ⟨(Twelve.center j.s).toNat-200,by unfold Twelve.center;omega,fun m on => ?_⟩
  rw [sectorIndex on]
  simp only [ite_true]
  unfold Twelve.center
  omega

/-- One member of an outer sector gives an earlier member at every pitch of that sector. -/
theorem oneSide (on : m < j.s.Q) (area : sector j.s o (pitch j o (edge j.s D m)) D)
    (au : a ≤ u) (last : v ≤ t) (room : u+400000000*((j.s.Q:Time)*j.s.high) ≤ v)
    (here : belonging j.A o (pitch j o (edge j.s D m)) v) :
    ∀ k < j.s.Q, sector j.s o (pitch j o k) D →
      ∃ T, u ≤ T ∧ T ≤ v ∧ belonging j.A o (pitch j o k) T := by
  intro k ok side
  obtain ⟨n,nQ,law⟩ := top j o D
  obtain ⟨l,lQ,rfl⟩ : ∃ l < j.s.Q, k = edge j.s D l := by
    cases D
    · exact ⟨j.s.Q-1-k,by omega,by simp [edge];omega⟩
    exact ⟨k,ok,by simp [edge]⟩
  have mn := (law m on).mp area
  have ln := (law l lQ).mp side
  have big := stockWidth j
  have wide : 4000000000000*j.s.high ≤ (j.s.Q:Time)*j.s.high := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by omega)) zero_le
  have inCost : ((n-m:ℕ):Time)*(4000000*j.s.high) ≤ 4000000*((j.s.Q:Time)*j.s.high) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : n-m ≤ j.s.Q)) zero_le) zero_le
  have outCost : (((n-l)/32+1:ℕ):Time)*(11000000000*j.s.high) ≤
      343750000*((j.s.Q:Time)*j.s.high)+11000000000*j.s.high := by
    have c : 32*((((n-l)/32+1:ℕ)):Time) ≤ (j.s.Q:Time)+32 := by
      exact_mod_cast (by omega : 32*((n-l)/32+1) ≤ j.s.Q+32)
    have z := mul_le_mul_of_nonneg_right c (zero_le : 0 ≤ 343750000*j.s.high)
    calc
      _ = 32*(((n-l)/32+1:ℕ):Time)*(343750000*j.s.high) := by ring
      _ ≤ _ := z
      _ = _ := by ring
  let w := u+(((n-l)/32+1:ℕ):Time)*(11000000000*j.s.high)
  have inside : w+((n-m:ℕ):Time)*(4000000*j.s.high) ≤ v := by
    refine le_trans ?_ room
    unfold w
    rify at inCost outCost wide ⊢
    have := NNReal.coe_nonneg j.s.high
    linarith
  obtain ⟨c,wc,cv,deep⟩ := W.walkIn (n-m) m (by omega)
    (fun i hi => (law _ (by omega)).mpr (by omega)) (au.trans le_self_add) last inside here
  rw [show m+(n-m) = l+(n-l) by omega] at deep
  obtain ⟨T,uT,Tc,mem⟩ := W.walkOut (n-l) l (by omega)
    (fun i hi => (law _ (by omega)).mpr (by omega)) au (cv.trans last) wc deep
  exact ⟨T,uT,Tc.trans cv,mem⟩

theorem later (au : a ≤ u) : Field (g:=g) j o u t :=
  ⟨W.dry.later au,W.floor.trans au,fun _ h => W.spent _ ⟨au.trans h.1,h.2⟩,
    fun _ h => W.paid _ ⟨au.trans h.1,h.2⟩⟩

theorem half (au : a ≤ u) (room : b+14000000000*j.s.high ≤ t)
    (size : b+14000000000*j.s.high ≤ u+reachSpan j.s)
    (seen : ∀ k < j.s.Q, sector j.s o (pitch j o k) D →
      ∃ T, b+14000000000*j.s.high ≤ T ∧ T ≤ t ∧ belonging j.A o (pitch j o k) T) :
    Half (g:=g) j o u b t D := by
  have L := W.later au
  exact ⟨L.dry,seen,L.floor,L.spent,room,size,fun v h => L.paid v ⟨h.1,h.2.trans room⟩⟩

omit W in
theorem slotIn (s : Level) (lim : i ≤ 600) : Wide.slot s i < s.Q := by
  have := reach_modulus s
  unfold Wide.slot Twelve.center
  omega

omit W in
/-- The panel of 601 central sites, with the end on one side held. -/
theorem panel (H : Half (g:=g) j o u b t D) (ub : u ≤ b) : Wide.Panel (g:=g) j o u b := by
  have size := reach_modulus j.s
  refine ⟨fun i h => H.throughout (slotIn _ h) le_rfl ub le_rfl ub,?_⟩
  cases D
  · refine ⟨600,.inr rfl,fun v date => ?_⟩
    apply (H.side date (aimPitch (D:=false) (i:=Wide.slot j.s 600) (slotIn _ le_rfl) ?_)).1
    simp only [Wide.slot,Twelve.center,Bool.false_eq_true,↓reduceIte];omega
  refine ⟨0,.inl rfl,fun v date => ?_⟩
  apply (H.side date (aimPitch (D:=true) (i:=Wide.slot j.s 0) (slotIn _ (by omega)) ?_)).1
  simp only [Wide.slot,Twelve.center,↓reduceIte];omega

/-- WHOLE, first half: one member in an outer sector, on either side, at the end of a long young interval gives the
hypotheses of the band theorem for both sides. -/
theorem band (on : m < j.s.Q) (area : sector j.s o (pitch j o (edge j.s D m)) D)
    (room : a+900000000*((j.s.Q:Time)*j.s.high) ≤ t)
    (here : belonging j.A o (pitch j o (edge j.s D m)) t) : PaidBand (g:=g) j o a t := by
  have size := reach_modulus j.s
  have big := stockWidth j
  have wide : 4000000000000*j.s.high ≤ (j.s.Q:Time)*j.s.high := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by omega)) zero_le
  have reach : reachSpan j.s = 10000000*((j.s.Q:Time)*j.s.high) := by rw [reachSpan,mul_assoc]
  have nn := NNReal.coe_nonneg j.s.high
  let M := (j.s.Q:Time)*j.s.high
  change _ ≤ M at wide
  change _ = 10000000*M at reach
  change a+900000000*M ≤ t at room
  let s := a+3014000000000*j.s.high
  let c := s+400000000*M
  let b := c+1300000000000000*j.s.high
  let d := b+14000000000*j.s.high
  have dt : d+400000000*M ≤ t := by
    refine le_trans ?_ room
    unfold d b c s
    rify at wide ⊢
    linarith
  have ac : a ≤ c := le_self_add.trans le_self_add
  have ad : a ≤ d := ac.trans (le_self_add.trans le_self_add)
  have first := W.oneSide on area ad le_rfl dt here
  have H : Half (g:=g) j o c b t D := W.half ac (le_self_add.trans dt) (by
    rw [reach]
    unfold b
    rify at wide ⊢
    linarith) first
  obtain ⟨w,cw,wb,full⟩ := Wide.across (panel H le_self_add) le_rfl
  have wt : w ≤ t := (le_self_add.trans wb).trans (le_self_add.trans (le_self_add.trans dt))
  have cw' : s+400000000*M ≤ w := le_self_add.trans cw
  have good : a+3000000000000*j.s.high+14000000000*j.s.high ≤ s := by
    unfold s
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  intro E
  refine W.half le_rfl (good.trans (le_self_add.trans (cw'.trans wt))) ?_ ?_
  · rw [reach]
    rify at wide ⊢
    linarith
  -- a central member on side E, at 200 pitches from the centre
  have core (i : ℕ) (lo : 45 ≤ i) (hi : i ≤ 555) :=
    full w ⟨le_rfl,le_self_add⟩ i lo hi
  have start : ∃ l < j.s.Q, sector j.s o (pitch j o (edge j.s E l)) E ∧
      belonging j.A o (pitch j o (edge j.s E l)) w := by
    cases E
    · have h := core 500 (by omega) (by omega)
      have eq : edge j.s false (j.s.Q-1-Wide.slot j.s 500) = Wide.slot j.s 500 := by
        have := slotIn j.s (i:=500) (by omega)
        simp only [edge,Bool.false_eq_true,ite_false];omega
      refine ⟨j.s.Q-1-Wide.slot j.s 500,by omega,?_,by rw [eq];exact h⟩
      rw [sectorIndex (by omega)]
      simp only [Bool.false_eq_true,ite_false]
      unfold Wide.slot Twelve.center
      omega
    have h := core 100 (by omega) (by omega)
    refine ⟨Wide.slot j.s 100,slotIn _ (by omega),?_,h⟩
    rw [sectorIndex (slotIn _ (by omega))]
    simp only [ite_true]
    unfold Wide.slot Twelve.center
    omega
  obtain ⟨l,lQ,zone,mem⟩ := start
  intro k ok side
  obtain ⟨T,sT,Tw,hit⟩ := W.oneSide lQ zone (le_self_add : a ≤ s) wt cw' mem k ok side
  exact ⟨T,good.trans sT,Tw.trans wt,hit⟩

/-- WHOLE: a long stretch, near the start of the interval, in which the entire row is a colony body. -/
theorem whole (on : m < j.s.Q) (area : sector j.s o (pitch j o (edge j.s D m)) D)
    (room : a+900000000*((j.s.Q:Time)*j.s.high) ≤ t)
    (here : belonging j.A o (pitch j o (edge j.s D m)) t)
    (young : ∀ v ∈ Set.Icc a t, ∀ x, belonging j.A o x v → posAge j x v < j.s.U-1) :
    ∃ v, a+6600000000*j.s.high ≤ v ∧ v+900000000001*j.s.high ≤ a+3000000000000*j.s.high ∧
      ∀ z ∈ Set.Icc v (v+900000000001*j.s.high), members j.r j.h o z := by
  have P := W.band on area room here
  refine body P fun v h => young v ⟨h.1,h.2.trans ?_⟩
  refine le_trans ?_ (P true).room
  rw [add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

end Field

#print axioms Field.whole

end Seen
end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
