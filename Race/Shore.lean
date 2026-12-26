module

public import Race.Inner
public import Gacs.Paper.Time19.PressureRipeRangeDay
public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureRipeRangePrice

/-! §21.12. The ground around a round, after the date `stop`. A live cell which is not a germ got its age and its place, call
by call, from a germ which had reached the last age. A germ needs a long time to reach it. So during one more life of
a germ all the cells near the round which are not germs are young, and each one comes from a germ of its own home. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)

section
variable {s : Level} {i : Input (Control.S s)} {d : D s}

/-- Where a live cell which is not a germ comes from. -/
theorem shoreSource (step : Follows i d) (old : i.center.2.kind ≠ .vac) (live : d.kind.live) (no : d.kind ≠ .germ) :
    (i.center.2.kind.live ∧ i.center.2.kind ≠ .germ ∧ d.core.val.addr = i.center.2.core.val.addr ∧
      d.core.val.age = ageOut i) ∨
    (i.center.2.kind.live ∧ i.center.2.kind ≠ .germ ∧ i.center.2.core.val.age.val = s.U-1 ∧ d.core.val.age.val = 0 ∧
      d.core.val.addr.val = i.center.2.core.val.addr.val % (s.Q:ℤ)) ∨
    (i.center.2.kind = .germ ∧ innerAddr s i.center.2.core.val.addr.val ∧ i.center.2.core.val.age.val = s.U-1 ∧
      d.core.val.age.val = 0 ∧ d.core.val.addr = i.center.2.core.val.addr) ∨
    (∃ r, i.adjacent r = true ∧ (i.side r).2.kind.live ∧ (i.side r).2.kind ≠ .germ ∧
      (i.side r).2.core.val.addr.val = d.core.val.addr.val + sign r ∧ d.core.val.age = (i.side r).2.core.val.age) := by
  by_cases alive : i.center.2.kind.live
  · have eq : d.core.val.toHead = (change i).core.val.toHead := step.head live.1
    rcases (step.survivor alive live).2 with ⟨-,prev⟩|⟨endAt,free,prev⟩
    · rw [prev] at eq
      have ad := congrArg Head.addr eq
      have ag := congrArg Head.age eq
      have kind := congrArg Head.kind eq
      exact .inl ⟨alive,fun h => no (kind.trans h),ad,ag⟩
    rw [prev] at eq
    have ag : d.core.val.age.val = 0 := congrArg (fun x => x.age.val) eq
    have ad : d.core.val.addr.val = i.center.2.core.val.addr.val % (s.Q:ℤ) := congrArg (fun x => x.addr.val) eq
    by_cases germ : i.center.2.kind = .germ
    · have inn : innerAddr s i.center.2.core.val.addr.val := by
        by_contra h
        exact free (.inr ⟨germ,h⟩)
      refine .inr (.inr (.inl ⟨germ,inn,endAt.1,ag,Subtype.ext (ad.trans ?_)⟩))
      exact Int.emod_eq_of_lt inn.1 inn.2
    exact .inr (.inl ⟨alive,germ,endAt.1,ag,ad⟩)
  have lat : i.center.2.kind = .latent := Classical.byContradiction fun h => alive ⟨old,h⟩
  obtain ⟨r,k,z,_,_,ad,pos,valid,write⟩ := step.nongerm lat live no
  have place := congrArg (fun c => c.addr.val) write
  have copy := congrArg (fun c => c.age) write
  have kind := congrArg (fun c => c.kind) write
  change d.core.val.addr.val = z.val at place
  refine .inr (.inr (.inr ⟨r,((animate_iff _ _).mp ad).2.2,valid.2.1,fun h => no (kind.trans (valid.2.2.1.mpr h)),?_,copy⟩))
  rw [place];exact pos

/-- The place of a cell which is not a germ is less than one colony away from its colony. -/
theorem shoreUsual (live : d.kind.live) (no : d.kind ≠ .germ) :
    -(s.Q:ℤ) ≤ d.core.val.addr.val ∧ d.core.val.addr.val < 2*s.Q := by
  have l : Twelve.legal d.core.val.toHead := d.core.property
  have k : d.core.val.toHead.kind = d.kind := rfl
  unfold Twelve.legal at l
  rw [k] at l
  have q : 0 < s.Q := by have := (stages s).1; omega
  cases h : d.kind with
  | vac => exact absurd h live.1
  | latent => exact absurd h live.2
  | germ => exact absurd h no
  | member => rw [h] at l; change innerAddr s _ at l; unfold innerAddr at l; omega
  | growth j => rw [h] at l; exact l.1
  | channel j => rw [h] at l; exact l.1
end

namespace Ripe
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c : ℤ} {q t : Time} {n : ℕ} {i : Address j.s}

/-- What a cell in the n-th ring has paid. -/
def tide (j : Stage p δ) (c : ℤ) (n : ℕ) (t : Time) :=
  ∀ i : Address j.s, (col j c i.val t).core.val.addr = i → otherLive (col j c i.val t) →
    balanceAt j.s n ≤ 4*t ∧ (4*t ≤ balanceAt j.s n + slice j.s →
      balanceAt j.s n + ((col j c i.val t).core.val.age.val:Time)*j.s.low ≤ 4*t)

theorem balance_succ (s : Level) (n : ℕ) : balanceAt s (n+1) ≤ balanceAt s n + slice s := by
  unfold balanceAt
  rw [min_add]
  refine min_le_min ?_ le_self_add
  push_cast
  exact le_of_eq (by ring)

theorem slice_lt (s : Level) : slice s < ((s.U-1:ℕ):Time)*s.low := by
  have lo : (0:Time) < s.low := (limits s).2.2.1
  have a := stages s
  unfold slice
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) lo

theorem young_of {s : Level} {B : Time} {a : ℕ} (pay : B + (a:Time)*s.low ≤ 4*q) (cap : 4*q ≤ B + slice s) : a < s.compute := by
  have lo : (0:Time) < s.low := (limits s).2.2.1
  have le := le_of_add_le_add_left (pay.trans cap)
  unfold slice at le
  have := Nat.cast_le.mp (le_of_mul_le_mul_right le lo)
  have := (stages s).2.1
  have : 0 < s.compute := by have := stages s; omega
  omega

theorem farBand.shift {c' : ℤ} (h : farBand j.s x c (n+1)) (d : |c'-c| ≤ big j.s.plan j.s.n) : farBand j.s x c' n := by
  unfold farBand at h ⊢
  have := abs_sub_abs_le_abs_sub (c'-x) (c-x)
  rw [show c'-x-(c-x) = c'-c by ring] at this
  push_cast at h
  linarith

theorem wideCost (start : j.startBirth) (loc : LocalInput j.trial p.orbit j.n x j.w) (space : farBand j.s x c 0)
    (cap : t ≤ byFinish p.plan j.n) : germCost j c t := by
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m → v ≤ byFinish p.plan j.n → germCost j c v from this _ t rfl cap
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid i live addr
    have ok : (col j c i.val v).kind.live := by rw [live];decide
    obtain ⟨q,r,older,lag,rq,delay,same,on,act⟩ := priorWide start loc space paid ok
    have early : q ≤ v := le_self_add.trans lag
    have atQ := ih _ (older.trans_eq date) q rfl (early.trans paid)
    have atR := ih _ ((Nat.floor_mono rq.le).trans_lt (older.trans_eq date)) r rfl (rq.le.trans (early.trans paid))
    exact atQ.step early delay atR same on act live addr

theorem farBand.less {m n : ℕ} (h : farBand j.s x c n) (le : m ≤ n) : farBand j.s x c m := by
  unfold farBand at h ⊢
  have pos : (0:ℤ) ≤ big j.s.plan j.s.n := by unfold big; positivity
  have : (m:ℤ)*big j.s.plan j.s.n ≤ (n:ℤ)*big j.s.plan j.s.n := mul_le_mul_of_nonneg_right (by exact_mod_cast le) pos
  linarith

/-- The colony of a cell and the colony of the same cell one period earlier. -/
theorem oldHome (i : Address j.s) (z : Address j.s) (shift : i.val = z.val % (j.s.Q:ℤ))
    (u : -(j.s.Q:ℤ) ≤ z.val ∧ z.val < 2*j.s.Q) :
    ∃ c', body j c' z.val = body j c i.val ∧ |c-c'| ≤ big j.s.plan j.s.n := by
  refine ⟨body j c i.val - (z.val-center j.s)*j.s.B,by unfold body; ring,?_⟩
  have B : (big j.s.plan j.s.n:ℤ) = (j.s.Q:ℤ)*j.s.B := by exact_mod_cast (limits j.s).1
  have pos : (0:ℤ) ≤ j.s.B := by positivity
  have q : (0:ℤ) < j.s.Q := by have := (stages j.s).1; omega
  rw [show c-(body j c i.val - (z.val-center j.s)*j.s.B) = (z.val-i.val)*j.s.B by unfold body; ring,abs_mul,
    abs_of_nonneg pos,B]
  refine mul_le_mul_of_nonneg_right ?_ pos
  have e := Int.emod_add_mul_ediv z.val j.s.Q
  have lo := Int.emod_nonneg z.val q.ne'
  have hi := Int.emod_lt_of_pos z.val q
  rw [← shift] at e lo hi
  have a1 : z.val / (j.s.Q:ℤ) < 2 := Int.ediv_lt_of_lt_mul q (by linarith [u.2])
  have a2 : -1 ≤ z.val / (j.s.Q:ℤ) := Int.le_ediv_of_mul_le q (by linarith [u.1])
  have : z.val - i.val = j.s.Q*(z.val/(j.s.Q:ℤ)) := by linarith
  rw [this,abs_mul,abs_of_pos q]
  have : |z.val/(j.s.Q:ℤ)| ≤ 1 := by rw [abs_le]; omega
  nlinarith

theorem tideAll (start : j.startBirth) (loc : LocalInput j.trial p.orbit j.n x j.w) (space : farBand j.s x c n)
    (cap : t ≤ byFinish p.plan j.n) : tide j c n t := by
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m → v ≤ byFinish p.plan j.n → ∀ n c, farBand j.s x c n → tide j c n v from
    this _ t rfl cap n c space
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid n c space i addr live
    obtain ⟨q,r,older,lag,rq,delay,same,on,act⟩ := priorWide start loc space paid live.1
    have early : q ≤ v := le_self_add.trans lag
    have qcap := early.trans paid
    have prev := ih _ (older.trans_eq date) q rfl qcap
    have four : 4*q ≤ 4*v := mul_le_mul_of_nonneg_left early zero_le
    have tick : 4*q + j.s.low ≤ 4*v := by
      calc 4*q+j.s.low = 4*(q+j.s.low/4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left lag zero_le
    rcases shoreSource act (((p.present _ _).mp on)) live.1 live.2 with ⟨was,no,place,age⟩|⟨was,no,top,age,place⟩|⟨germ,inn,top,age,place⟩|⟨r,see,was,no,pos,age⟩
    · have own : (col j c i.val q).core.val.addr = i := place.symm.trans addr
      obtain ⟨lo,hi⟩ := prev n c space i own ⟨was,no⟩
      refine ⟨lo.trans four,fun room => ?_⟩
      have roomQ : 4*q ≤ balanceAt j.s n + slice j.s := four.trans room
      have old := hi roomQ
      have small := young_of old roomQ
      have step : ((col j c i.val v).core.val.age.val) ≤ (col j c i.val q).core.val.age.val + 1 := by
        rw [age]
        apply ageSmall (i:=atCol j c i.val q) small
        intro u sight good
        have pos : ((atCol j c i.val q).side u).2.core.val.addr.val = i.val + sign u := by
          have pos : ((atCol j c i.val q).side u).2.core.val.addr.val =
            (col j c i.val q).core.val.addr.val + sign u := good.next
          rw [own] at pos; exact pos
        have eq := sameRootSide sight pos
        have mem : ((atCol j c i.val q).side u).2.kind = .member := good.that.1
        have h₁ := (prev n c space ((atCol j c i.val q).side u).2.core.val.addr (by rw [eq])
          (by rw [eq]; exact ⟨by rw [mem]; decide,by rw [mem]; decide⟩)).2 roomQ
        rw [eq] at h₁
        exact young_of h₁ roomQ
      have cast : ((col j c i.val v).core.val.age.val:Time) ≤ (col j c i.val q).core.val.age.val + 1 := by
        exact_mod_cast step
      calc _ ≤ balanceAt j.s n + (((col j c i.val q).core.val.age.val:Time)+1)*j.s.low :=
            add_le_add_right (mul_le_mul_of_nonneg_right cast zero_le) _
        _ = (balanceAt j.s n + ((col j c i.val q).core.val.age.val:Time)*j.s.low) + j.s.low := by ring
        _ ≤ 4*q+j.s.low := add_le_add_left old _
        _ ≤ _ := tick
    · have good : balanceAt j.s n ≤ 4*v := by
        rcases n with _|n
        · unfold balanceAt; simp
        obtain ⟨c',same',near⟩ := oldHome (c:=c) i (col j c i.val q).core.val.addr
          ((congrArg Subtype.val addr).symm.trans place) (shoreUsual was no)
        have colEq : col j c' (col j c i.val q).core.val.addr.val q = col j c i.val q := by
          unfold col at same' ⊢; rw [same']
        obtain ⟨lo,hi⟩ := prev n c' (space.shift (by rwa [abs_sub_comm])) (col j c i.val q).core.val.addr (by rw [colEq])
          (by rw [colEq]; exact ⟨was,no⟩)
        rw [colEq,show (col j c i.val q).core.val.age.val = j.s.U-1 from top] at hi
        have late : balanceAt j.s n + slice j.s ≤ 4*q := by
          by_contra! h
          exact (((add_lt_add_right (slice_lt j.s) _).trans_le (hi h.le)).trans h).false
        exact (balance_succ j.s n).trans (late.trans four)
      refine ⟨good,fun _ => ?_⟩
      rw [age,Nat.cast_zero,zero_mul,add_zero]; exact good
    · have own : (col j c i.val q).core.val.addr = i := place.symm.trans addr
      have cost := wideCost start loc (space.less (Nat.zero_le _)) qcap i germ own
      have : launchCost j.s ≤ q := by
        refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le) cost
        unfold ticksAt
        rw [show (col j c i.val q).core.val.age.val = j.s.U-1 from top]
        exact Nat.le_add_right _ _
      have good : balanceAt j.s n ≤ 4*v :=
        (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left this zero_le).trans four)
      refine ⟨good,fun _ => ?_⟩
      rw [age,Nat.cast_zero,zero_mul,add_zero]; exact good
    rw [addr] at pos
    have eq := sameRootSide see pos
    obtain ⟨lo,hi⟩ := prev n c space ((atCol j c i.val q).side r).2.core.val.addr (by rw [eq]) (by rw [eq]; exact ⟨was,no⟩)
    rw [eq] at hi
    refine ⟨lo.trans four,fun room => ?_⟩
    rw [age]
    exact (hi (four.trans room)).trans four

/-- A longer horizon. The slack of the clock of 21.12 is an eighth of the computing time, not only a few widths: every stage
of a germ may then lose a few widths. -/
def duskCalls (s : Level) := 132*s.U+10000*s.Q+s.compute/8
def dusk {g : Goal} (e : Round g) : Time := e.stop + ((duskCalls e.j.s:ℕ):Time)*e.j.s.high

theorem duskNumbers (s : Level) (room : 1024 ≤ s.plan.K) (rich : 400000000 ≤ s.plan.R) :
    2*scale s+duskCalls s+900000000001 ≤ 2*hiFactor s.plan.R s.n ∧
    4*(2*scale s+duskCalls s)*1000071 ≤ (4*(p₁*(s.U-1))+(s.compute-1))*1000000 ∧
    4*(p₁*(s.U-1)) ≤ 1700*(s.compute-1) := by
  have q := (stages s).1
  have big : 400000000*s.Q ≤ scale s := by
    have p : 1 ≤ s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
    exact Nat.mul_le_mul_right _ (rich.trans (Nat.le_mul_of_pos_right _ p))
  have u : s.U = 2*s.compute + scale s + 13*s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale
    ring
  have k : 1024*scale s ≤ s.compute := by
    rw [Level.compute,mul_assoc s.plan.K,mul_assoc s.plan.K]
    exact Nat.mul_le_mul_right _ room
  have high : 132*s.U ≤ hiFactor s.plan.R s.n :=
    (Twelve.elapsed s).symm.le.trans (large_factors s.plan.large s.n).2.2.1
  unfold duskCalls
  rw [show p₁ = 132 by rfl]
  omega

theorem duskBudget {g : Goal} (e : Round g) : dusk e + 900000000001*e.j.s.high ≤ byFinish (installed g).plan e.j.n ∧
    4*dusk e ≤ 4*launchCost e.j.s + slice e.j.s ∧ balanceAt e.j.s 1700 = 4*launchCost e.j.s := by
  obtain ⟨enough,margin,surplus⟩ := duskNumbers e.j.s (room1024 e) (huge g)
  have cap : dusk e ≤ ((2*scale e.j.s+duskCalls e.j.s:ℕ):Time)*e.j.s.high := by
    have early := e.early
    unfold dusk
    rw [Nat.cast_add (2*scale e.j.s),add_mul,Nat.cast_mul 2,Nat.cast_ofNat]
    exact add_le_add_left early _
  refine ⟨?_,?_,?_⟩
  · have small : (2*scale e.j.s+duskCalls e.j.s) * Eleven.upper e.j.s.plan.R e.j.s.n +
        900000000001*Eleven.upper e.j.s.plan.R e.j.s.n ≤ 2*Eleven.upper e.j.s.plan.R (e.j.s.n+1) := by
      rw [←add_mul,Eleven.upper,mul_left_comm,mul_comm (Eleven.upper _ _)]
      exact Nat.mul_le_mul_right _ enough
    refine (add_le_add_left cap _).trans (le_trans ?_ le_add_self)
    change _ ≤ 2*(Eleven.upper e.j.s.plan.R (e.j.s.n+1):Time)
    unfold Level.high
    exact_mod_cast small
  · refine (mul_le_mul_of_nonneg_left cap zero_le).trans ?_
    have grant := shiftPrice e.j.s margin
    generalize 2*scale e.j.s+duskCalls e.j.s = m at grant
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul] at grant
    unfold launchCost slice
    simpa only [mul_assoc,Nat.cast_ofNat] using grant
  · apply min_eq_right
    have grant := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr surplus)
      (zero_le : (0:Time) ≤ e.j.s.low)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul 1700,Nat.cast_ofNat] at grant
    unfold launchCost slice
    simpa only [mul_assoc,Nat.cast_ofNat] using grant

section
variable {g : Goal} {e : Round g} {i : Address e.j.s}
/-- Near the round every cell which is not a germ is young, up to the horizon. -/
theorem freshShore (seed : Seeded) (space : |c-e.x| ≤ 200*big (installed g).plan e.j.n) (cap : t ≤ dusk e)
    (own : (col e.j c i.val t).core.val.addr = i) (live : otherLive (col e.j c i.val t)) :
    4*launchCost e.j.s ≤ 4*t ∧ (col e.j c i.val t).core.val.age.val < e.j.s.compute := by
  obtain ⟨b1,b2,b3⟩ := duskBudget e
  have band : farBand e.j.s e.x c 1700 := by
    unfold farBand
    have : big e.j.s.plan e.j.s.n = big (installed g).plan e.j.n := rfl
    rw [this]; push_cast; linarith
  obtain ⟨lo,hi⟩ := tideAll (seed g e.j) e.waiting.1 band ((cap.trans le_self_add).trans b1) i own live
  rw [b3] at lo hi
  have room := (mul_le_mul_of_nonneg_left cap (zero_le : (0:Time) ≤ 4)).trans b2
  exact ⟨lo,young_of (hi room) room⟩

/-- Every live cell near the round which is not a germ comes from a germ of its own home which had the last age. -/
theorem fromHome (seed : Seeded) (space : |c-e.x| ≤ 100*big (installed g).plan e.j.n) (cap : t ≤ dusk e)
    (own : (col e.j c i.val t).core.val.addr = i) (live : otherLive (col e.j c i.val t)) :
    ∃ (k : Address e.j.s) (q : Time), ⌊q⌋₊ < ⌊t⌋₊ ∧ q ≤ t ∧ innerAddr e.j.s k.val ∧ here e c k q ∧
      (col e.j c k.val q).core.val.age.val = e.j.s.U-1 := by
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m → v ≤ dusk e → ∀ i : Address e.j.s, (col e.j c i.val v).core.val.addr = i →
      otherLive (col e.j c i.val v) → ∃ (k : Address e.j.s) (q : Time), ⌊q⌋₊ < ⌊v⌋₊ ∧ q ≤ v ∧ innerAddr e.j.s k.val ∧ here e c k q ∧
      (col e.j c k.val q).core.val.age.val = e.j.s.U-1 from this _ t rfl cap i own live
  have big0 : (0:ℤ) ≤ big (installed g).plan e.j.n := by unfold big; positivity
  have band : farBand e.j.s e.x c 0 := by
    unfold farBand
    have : big e.j.s.plan e.j.s.n = big (installed g).plan e.j.n := rfl
    rw [this]; push_cast; linarith
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid i addr live
    obtain ⟨b1,_,_⟩ := duskBudget e
    obtain ⟨q,r,older,lag,rq,delay,same,on,act⟩ := priorWide (seed g e.j) e.waiting.1 band ((paid.trans le_self_add).trans b1) live.1
    have early : q ≤ v := le_self_add.trans lag
    have prev := fun i own live => ih _ (older.trans_eq date) q rfl (early.trans paid) i own live
    have pass : (∃ (k : Address e.j.s) (z : Time), ⌊z⌋₊ < ⌊q⌋₊ ∧ z ≤ q ∧ innerAddr e.j.s k.val ∧ here e c k z ∧
        (col e.j c k.val z).core.val.age.val = e.j.s.U-1) → ∃ (k : Address e.j.s) (z : Time), ⌊z⌋₊ < ⌊v⌋₊ ∧ z ≤ v ∧
        innerAddr e.j.s k.val ∧ here e c k z ∧ (col e.j c k.val z).core.val.age.val = e.j.s.U-1 :=
      fun ⟨k,z,a,b,c,d,f⟩ => ⟨k,z,a.trans older,b.trans early,c,d,f⟩
    rcases shoreSource act (((installed g).present _ _).mp on) live.1 live.2 with ⟨was,no,place,age⟩|⟨was,no,top,age,place⟩|⟨germ,inn,top,age,place⟩|⟨r,see,was,no,pos,age⟩
    · exact pass (prev i (place.symm.trans addr) ⟨was,no⟩)
    · exfalso
      obtain ⟨c',same',near⟩ := oldHome (j:=e.j) (c:=c) i (col e.j c i.val q).core.val.addr
        ((congrArg Subtype.val addr).symm.trans place) (shoreUsual was no)
      have colEq : col e.j c' (col e.j c i.val q).core.val.addr.val q = col e.j c i.val q := by
        unfold col at same' ⊢; rw [same']
      have near' : |c-c'| ≤ big (installed g).plan e.j.n := near
      have young := (freshShore (c:=c') seed (by rw [abs_le] at *; omega) (early.trans paid)
        (by rw [colEq]) (by rw [colEq]; exact ⟨was,no⟩)).2
      rw [colEq,show (col e.j c i.val q).core.val.age.val = e.j.s.U-1 from top] at young
      have := stages e.j.s
      omega
    · have own : (col e.j c i.val q).core.val.addr = i := place.symm.trans addr
      exact ⟨i,q,older,early,own ▸ inn,⟨germ,congrArg Subtype.val own⟩,top⟩
    rw [addr] at pos
    have eq := sameRootSide see pos
    exact pass (prev ((atCol e.j c i.val q).side r).2.core.val.addr (by rw [eq]) (by rw [eq]; exact ⟨was,no⟩))
end
#print axioms fromHome

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
