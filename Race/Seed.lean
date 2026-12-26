module

public import Race.Census
public import Race.Tint
public import Race.Loosen

/-! §21.11. Near the station a home can be found at any date. If no germ near a place is old for a while, the germs there are
young centers and nothing attacks them, so a new center lives; the home around it is whole. If there is an old germ, the census
shows its home. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c y z : ℤ} {i k m : Address e.j.s} {r : Bool} {a b q s t u v w : Time}

/-- No germ near z is old in this window. -/
structure Tender (e : Round g) (z : ℤ) (a b : Time) : Prop where
  mid : |z-e.x| ≤ 65*big (installed g).plan e.j.n
  cap : b ≤ e.stop
  young : ∀ t ∈ Set.Icc a b, ∀ x, |x-z| ≤ 16*(e.j.s.B:ℤ) → (e.j.data x t).kind = .germ → (e.j.data x t).core.val.age.val < 60000000

/-- A germ whose records name no arm. -/
def Bare {s : Level} (d : D s) : Prop := d.kind = .germ ∧ ∀ r, d.ends r = d.core.val.addr

namespace Tender
variable (T : Tender e z a b) (seed : Seeded) (day : t ∈ Set.Icc a b)
include T

theorem place (h : |y-z| ≤ 20*(e.j.s.B:ℤ)) : |y-e.x| ≤ 66*big (installed g).plan e.j.n ∧ near (installed g).plan e.j.n e.x y ∧
    coreGuard (installed g).plan e.j.n e.x y := by
  have B := unitB e
  have mid := T.mid
  have n : near (installed g).plan e.j.n e.x y := by
    unfold near
    rw [abs_le] at h mid
    omega
  refine ⟨?_,n,nearGuard n⟩
  rw [abs_le] at h mid ⊢
  omega

include seed day

/-- In the window all germs here are centers. -/
theorem centred (h : |y-z| ≤ 16*(e.j.s.B:ℤ)) (on : (e.j.data y t).kind = .germ) : (e.j.data y t).core.val.addr.val = center e.j.s := by
  have B := unitB e
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  have f := ageFloor seed (y:=y) (fun x hx => (T.place (y:=x) (by
    change |x-y| ≤ 2*(e.j.s.B:ℤ) at hx
    rw [abs_le] at h hx ⊢; omega)).2.2) (day.2.trans T.cap) on
  have a := T.young t day y h on
  by_contra off
  have one : 1 ≤ (centerDist (e.j.data y t).sprout.toCell).toNat := by
    change 1 ≤ (|(e.j.data y t).core.val.addr.val - center e.j.s|).toNat
    have := abs_pos.mpr (sub_ne_zero.mpr off)
    omega
  have := Nat.mul_le_mul_left e.j.s.plan.R one
  omega

/-- And none of them bids. -/
theorem mute (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (r : Bool) : ((sight e.j y t).side r).2.sprout.wish (!r) ≠ .germ := by
  have B := unitB e
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  intro wish
  rcases actualSide e.j y t r with empty|⟨x,near',live,eq⟩
  · rw [empty] at wish; exact Kind.noConfusion wish
  rw [eq] at wish
  have close : |x-z| ≤ 16*(e.j.s.B:ℤ) := by
    change Ten.nearSide e.j.s.B y r x at near'
    rw [abs_le] at h ⊢
    cases r <;> simp [Ten.nearSide] at near' <;> omega
  have guard := (T.place (y:=x) (close.trans (by omega))).2.2
  have capT := day.2.trans T.cap
  have germ := noMembers seed g e x guard t capT live
  have due := (wishDue seed guard capT germ wish).1
  have a := T.young t day x close germ
  have : e.j.s.plan.R*1 ≤ e.j.s.plan.R*((centerDist (e.j.data x t).sprout.toCell).toNat+1) := Nat.mul_le_mul_left _ (by omega)
  change 3*(e.j.s.plan.R*((centerDist (e.j.data x t).sprout.toCell).toNat+1)) ≤ 20*(e.j.data x t).core.val.age.val at due
  omega

/-- Such a cell is not attacked. -/
theorem free (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (on : Bare (e.j.data y t)) : ¬charged (sight e.j y t) ∧ ¬atCut (sight e.j y t) := by
  have B := unitB e
  have capT := day.2.trans T.cap
  obtain ⟨_,space,guard⟩ := T.place (y:=y) (h.trans (by omega))
  have age := T.young t day y (h.trans (by omega)) on.1
  have mid := T.centred seed day (h.trans (by omega)) on.1
  have ready := (Gap15.affordable (s:=e.j.s) (huge g)).fit
  have ages := stages e.j.s
  have large := huge g
  have old := beforeCompute g e (seed g e.j) (room1024 e) _ space t capT on.1
  change (e.j.data y t).core.val.age.val < e.j.s.compute at old
  have small : (e.j.data y t).core.val.age.val < Gap15.stopAt e.j.s := by omega
  have cov (r : Bool) : Control.covered (e.j.data y t).core.val r :=
    .inr (.inr (.inr ⟨on.1,.inr mid,.inl small⟩))
  refine ⟨fun call => ?_,fun cut => ?_⟩
  · obtain ⟨main,sub⟩ := noArms seed space capT
    rcases call.resolve_left main with ⟨r,win,_⟩|⟨r,_,bare,_⟩|⟨_,r,_,_,bare⟩|arm|⟨⟨_,bad⟩,_⟩|timeout
    · exact T.mute seed day h r win.2.1
    · rcases bare with bare|⟨_,_,off,_⟩
      · exact bare (cov r)
      · exact off (on.2 r)
    · exact bare (cov r)
    · exact (sub arm).elim
    · exact Kind.noConfusion (on.1.symm.trans bad)
    · exact (timeout.1.2.2.1.not_ge old.le).elim
  · have top : (e.j.data y t).core.val.age.val = e.j.s.U-1 := cut
    omega

/-- It stays as it is. -/
theorem stay (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (on : Bare (e.j.data y t)) (step : Follows (sight e.j y t) (e.j.data y v)) : Bare (e.j.data y v) := by
  obtain ⟨calm,early⟩ := T.free seed day h on
  have germ := (calmStep step on.1 calm early).1
  refine ⟨germ,fun r => ?_⟩
  have lone : ¬alignedGerm (sight e.j y t) r := by
    rintro ⟨_,kind,addr⟩
    rcases actualSide e.j y t r with empty|⟨x,near',live,eq⟩
    · rw [empty] at kind; exact Kind.noConfusion kind
    have B := unitB e
    have close : |x-z| ≤ 16*(e.j.s.B:ℤ) := by
      change Ten.nearSide e.j.s.B y r x at near'
      rw [abs_le] at h ⊢
      cases r <;> simp [Ten.nearSide] at near' <;> omega
    rw [eq] at kind
    change ((sight e.j y t).side r).2.core.val.addr.val = (e.j.data y t).core.val.addr.val + sign r at addr
    rw [eq,T.centred seed day close kind,T.centred seed day (h.trans (by omega)) on.1] at addr
    cases r <;> simp [sign] at addr
  rw [endStep step on.1 germ lone]
  exact (on.2 r).trans (captured step on.1 germ).1.symm

/-- A waiting cell is a new center at its next step. -/
theorem wakes (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (on : (e.j.data y t).kind = .latent) (step : Follows (sight e.j y t) (e.j.data y v))
    (day' : v ∈ Set.Icc a b) : Bare (e.j.data y v) := by
  have B := unitB e
  have capT := day.2.trans T.cap
  obtain ⟨_,space,guard⟩ := T.place (y:=y) (h.trans (by omega))
  have order := orders seed space capT
  have ng (k : Bool) : ¬Seventeen.offer (read (sight e.j y t)) k := by
    intro old
    have w : ((sight e.j y t).side k).2.sprout.wish (!k) = .member := old.2.1
    rcases order k (!k) with h|h <;> exact Kind.noConfusion (h.symm.trans w)
  have ex (k d : Bool) : ¬extRequest (sight e.j y t) k d := by
    intro old
    have w : ((sight e.j y t).side k).2.sprout.wish (!k) = Fourteen.ext d (!k) := old.2.2.2.1
    rcases order k (!k) with h|h <;> cases d <;> rw [h] at w <;> contradiction
  have nx (k d : Bool) : ¬dueExt (sight e.j y t) k d := fun old => ex k d old.1
  have no (k : Bool) : ¬gOrder (sight e.j y t) k := fun old => T.mute seed day h k old.2.1
  have pick : prefer (sight e.j y t) = germStart (sight e.j y t) := by
    simp only [prefer,ng,↓reduceDIte,Control.other_quiet _ ex,Control.plainOther,nx,no,↓reduceIte,false_and]
    exact ite_eq_right fun k => k.2.elim fun j k => k.elim fun g' k => ex j g' k
  have old : (sight e.j y t).center.2.kind = .latent := on
  have act : change (sight e.j y t) = germStart (sight e.j y t) := by
    rw [change,ite_eq_right (by rw [old];decide),ite_eq_left old,dormant,pick]
    exact ite_eq_right (show (germStart (sight e.j y t)).kind ≠ .vac by change Kind.germ ≠ .vac; decide)
  have germ : (e.j.data y v).kind = .germ := by rw [step.kind,act]; rfl
  refine ⟨germ,fun r => ?_⟩
  rcases step.bornEnds old germ r with same|⟨_,kind,_,addr,_⟩
  · exact same
  exfalso
  rcases actualSide e.j y t r with empty|⟨x,near',live,eq⟩
  · rw [empty] at kind; exact Kind.noConfusion kind
  have close : |x-z| ≤ 16*(e.j.s.B:ℤ) := by
    change Ten.nearSide e.j.s.B y r x at near'
    rw [abs_le] at h ⊢
    cases r <;> simp [Ten.nearSide] at near' <;> omega
  rw [eq] at kind addr
  rw [T.centred seed day close kind,T.centred seed day' (h.trans (by omega)) germ] at addr
  cases r <;> simp [sign] at addr

omit seed day in
/-- The next step of a cell after a date. -/
theorem onward (_seed : Seeded) (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (on : e.j.present y s) (room : s+e.j.s.high ≤ b) :
    ∃ q v, s ≤ q+e.j.s.high ∧ s < v ∧ v ≤ s+e.j.s.high ∧ q < v ∧ e.j.data y q = e.j.data y s ∧ Follows (sight e.j y q) (e.j.data y v) := by
  obtain ⟨_,space,_⟩ := T.place (y:=y) (h.trans (by have := unitB e; omega))
  obtain ⟨w,ws,sw,eq,last⟩ := Thirteen.latest e.j.ground.regular.right e.j.ground.regular.finite y s
  change e.j.h y s = e.j.h y w at eq
  have on' : e.j.present y w := by
    change e.j.M.L.present (e.j.h y w)
    rw [←eq]; exact on
  obtain ⟨q,v,wq,qv,vw,next,same,step⟩ := Trio.afterStamp space (((add_le_add_left ws _).trans room).trans T.cap) sw on'
  have sv : s < v := by
    by_contra! no
    exact next.1.not_ge (last v no next.2.1)
  refine ⟨q,v,(sv.le.trans vw).trans (add_le_add_left wq.le _),sv,vw.trans (add_le_add_left ws _),qv,same.trans ?_,step⟩
  exact congrArg (fun a => (e.j.cell a).2) eq.symm

omit day in
/-- A new center lives. -/
theorem lives (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (on : Bare (e.j.data y s)) (lo : a+e.j.s.high ≤ s) (su : s ≤ u) (ub : u ≤ b) :
    Bare (e.j.data y u) := by
  obtain ⟨_,space,_⟩ := T.place (y:=y) (h.trans (by have := unitB e; omega))
  let P (_ : ℕ) (d : D e.j.s) := Bare d
  have run : e.j.fundedAt y s u P := by
    apply Stage.pay_calls_from P su _ on (fun _ _ h => h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro w sw wu _ q qw wq _ step _ n _ hq
      refine T.stay seed ⟨?_,(qw.le.trans wu).trans ub⟩ h hq step
      exact le_of_add_le_add_right (lo.trans (sw.le.trans wq.le))
    · exact fun w _ wu => dayGuard e.waiting.1 space.inside ((((wu.trans ub).trans T.cap).trans e.time).trans le_self_add)
  obtain ⟨_,_,h,_⟩ := run
  exact h

omit day in
/-- A germ stays a germ until it waits. -/
theorem dims (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (on : (e.j.data y s).kind = .germ) (su : s ≤ u) (ub : u ≤ b)
    (no : ∀ t ∈ Set.Icc s u, (e.j.data y t).kind ≠ .latent) : (e.j.data y u).kind = .germ := by
  obtain ⟨_,space,guard⟩ := T.place (y:=y) (h.trans (by have := unitB e; omega))
  let P (_ : ℕ) (d : D e.j.s) := d.kind = .germ
  have run : e.j.fundedAt y s u P := by
    apply Stage.pay_calls_from P su _ on (fun _ _ h => h.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro w sw wu _ q qw wq _ step _ n _ hq
      have live : (sight e.j y q).center.2.kind.live := by
        change (e.j.data y q).kind.live
        rw [show (e.j.data y q).kind = .germ from hq]; decide
      exact noMembers seed g e y guard w ((wu.trans ub).trans T.cap) ⟨step.remains live,no w ⟨sw.le,wu⟩⟩
    · exact fun w _ wu => dayGuard e.waiting.1 space.inside ((((wu.trans ub).trans T.cap).trans e.time).trans le_self_add)
  obtain ⟨_,_,h,_⟩ := run
  exact h

end Tender

/-- The date at which a standing center came. -/
theorem birthOf (seed : Seeded) (home : housed e c) (on : here e c m w) :
    ∃ n : ℕ, ¬here e c m n ∧ (∀ t : Time, (↑(n+1):Time) ≤ t → t ≤ w → here e c m t) ∧
      ∀ a ≤ w, (∀ t ∈ Set.Icc a w, here e c m t) → (↑(n+1):Time) ≤ a := by
  let P (n : ℕ) := ∀ t : Time, (n:Time) ≤ t → t ≤ w → here e c m t
  have grid (a : Time) (all : ∀ t ∈ Set.Icc a w, here e c m t) (aw : a ≤ w) : P ⌊a⌋₊ := by
    intro t lo hi
    rcases le_total a t with h|h
    · exact all t ⟨h,hi⟩
    · exact hereGrid (all a ⟨le_rfl,aw⟩) (le_antisymm (Nat.floor_mono h) (Nat.le_floor lo))
  have found : ∃ n, P n := ⟨_,grid w (fun t ht => by obtain rfl := le_antisymm ht.1 ht.2; exact on) le_rfl⟩
  have pos : Nat.find found ≠ 0 := by
    intro zero
    have all := Nat.find_spec found
    rw [zero] at all
    exact never0 (seed g e.j) (home m).inside (all 0 (by simp) zero_le)
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have all : ∀ t : Time, (↑(n+1):Time) ≤ t → t ≤ w → here e c m t := by
    have := Nat.find_spec found
    rw [eq] at this; exact this
  refine ⟨n,fun h => ?_,all,fun a aw ha => ?_⟩
  · refine Nat.find_min found (m:=n) (by rw [eq]; exact Nat.lt_succ_self n) fun t lo hi => ?_
    rcases lt_or_ge t (↑(n+1):Time) with early|late
    · refine hereGrid h ?_
      rw [Nat.floor_natCast]
      exact (Nat.floor_eq_iff zero_le).mpr ⟨lo,by rwa [Nat.cast_succ] at early⟩
    · exact all t late hi
  · have := Nat.find_min' found (grid a ha aw)
    rw [eq] at this
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le zero_le)

/-- The home of a center which is still young is whole. -/
theorem Life.fresh_sound {L : Life e} (seed : Seeded) (_lo : (↑(L.b+1):Time) ≤ v) (cap : v ≤ e.stop)
    (all : ∀ t : Time, (↑(L.b+1):Time) ≤ t → t ≤ v → here e L.c L.m t) (young : ageAt e L.c L.m v < 60000000) : L.sound v := by
  by_contra no
  have H := high_one e
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  obtain ⟨i,q,n,nv,loss,_⟩ := firstFall (e:=L.round) seed L.home cap no
  have old : stands L.round L.c i q := loss.old
  have on : here e L.c i q := ⟨old.1,old.2.1⟩
  have since := old.2.2
  have eq : onset L.round L.c i = wave e.j L.b (dist e.j i) := ite_eq_left rfl
  rw [eq] at since
  have qn : q < (↑(n+1):Time) := loss.before
  have capQ : q ≤ e.stop := (qn.le.trans nv).trans cap
  have bq : (L.b:Time) ≤ q := le_trans (Nat.cast_le.mpr (by unfold wave; split <;> omega)) since
  by_cases zero : dist e.j i = 0
  · obtain rfl : i = L.m := Subtype.ext (by have := L.born.mid; unfold dist at zero; omega)
    have bn : L.b < n+1 := Nat.cast_lt.mp (bq.trans_lt qn)
    have now := all (↑(n+1):Time) (Nat.cast_le.mpr bn) nv
    have gone := takenAway loss.step old.1 loss.exit
    exact Kind.noConfusion (now.1.symm.trans gone)
  have later : (↑(L.b+1):Time) ≤ q := by
    by_cases b0 : L.b = 0
    · by_contra! early
      refine never0 (seed g e.j) (L.home i).inside (hereGrid on ?_)
      rw [Nat.floor_zero]
      symm
      rw [Nat.floor_eq_zero]
      rw [b0] at early
      simpa using early
    · rw [onset_cast (e:=e) _ _ b0] at since
      refine le_trans ?_ since
      push_cast
      refine add_le_add_right ?_ _
      have : (1:Time) ≤ (dist e.j i:Time) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
      calc (1:Time) ≤ (dist e.j i:Time) := this
        _ ≤ 4096*(dist e.j i:Time) := le_mul_of_one_le_left zero_le (by norm_num)
        _ ≤ _ := le_mul_of_one_le_right zero_le H
  obtain ⟨below,_,_⟩ := L.ages seed later capQ loss.base old
  have h1 := hereOld seed L.home.roomy capQ on
  have h2 := older seed L.home cap (qn.le.trans nv) (i:=L.m) fun s hs => all s (later.trans hs.1) hs.2
  have h3 : e.j.s.plan.R*1 ≤ e.j.s.plan.R*dist e.j i := Nat.mul_le_mul_left _ (by omega)
  change ageAt e L.c i q ≤ ageAt e L.c L.m q at below
  change 3*(e.j.s.plan.R*dist e.j i) ≤ 20*ageAt e L.c i q at h1
  omega

/-- A home seen near a date. -/
structure Found (e : Round g) (z : ℤ) (s t : Time) (D : ℤ) (L : Life e) (a : Time) : Prop where
  lo : (↑(L.b+1):Time) ≤ a
  from' : s ≤ a
  upto : a ≤ t
  sound : L.sound a
  close : |L.c-z| ≤ D

namespace Tender
variable (T : Tender e z a b) (seed : Seeded)
include T seed

theorem settle (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (lo : a ≤ s) (room : s+9000*e.j.s.high ≤ b)
    (cap : s + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop)
    (on : ∀ t ∈ Set.Icc s (s+9000*e.j.s.high), (e.j.data y t).kind = .germ) :
    ∃ L : Life e, Found e z s s (8*(e.j.s.B:ℤ)) L s := by
  have B := unitB e
  have long : s ≤ s+9000*e.j.s.high := le_self_add
  have germ := on s ⟨le_rfl,long⟩
  have day : s ∈ Set.Icc a b := ⟨lo,long.trans room⟩
  obtain ⟨c,k,home,at',on'⟩ := ownRoot (T.place (y:=y) (h.trans (by omega))).1 germ
  have near' : |y-z| ≤ 16*(e.j.s.B:ℤ) := h.trans (by omega)
  have mid : k.val = center e.j.s := on'.2.symm.trans (by
    rw [←at']; exact T.centred seed day near' germ)
  have all : ∀ t ∈ Set.Icc s (s+9000*e.j.s.high), here e c k t := by
    intro t ht
    have k1 := on t ht
    have k2 := T.centred seed ⟨lo.trans ht.1,ht.2.trans room⟩ near' k1
    rw [at'] at k1 k2
    exact ⟨k1,k2.trans mid.symm⟩
  obtain ⟨n,gone,stand,first⟩ := birthOf seed home (all _ ⟨long,le_rfl⟩)
  have ns := first s long all
  have ns' : (n:Time) ≤ s := (Nat.cast_le.mpr (Nat.le_succ n)).trans ns
  have born : Newborn e c k n := ⟨mid,gone,fun t lo' hi => stand t lo' (hi.trans (add_le_add_left ns' _)),
    ((add_le_add_left ns' _).trans room).trans T.cap,(add_le_add_left ns' _).trans cap⟩
  let L : Life e := ⟨c,k,n,born,home,fun pos => born.clean seed home pos⟩
  have capS := day.2.trans T.cap
  refine ⟨L,ns,le_rfl,le_rfl,L.fresh_sound seed ns capS (fun t lo' hi => stand t lo' (hi.trans long)) ?_,?_⟩
  · have := T.young s day y near' germ
    rw [at'] at this; exact this
  · have : c = y := by rw [at']; unfold body; rw [mid]; ring
    change |c-z| ≤ _
    rw [this]; exact h

/-- In a tender window a home is found. -/
theorem found (h : |y-z| ≤ 8*(e.j.s.B:ℤ)) (on : e.j.present y s) (lo : a+e.j.s.high ≤ s) (room : s+18001*e.j.s.high ≤ b)
    (cap : s + 9001*e.j.s.high + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) :
    ∃ (L : Life e) (v : Time), Found e z s (s+9001*e.j.s.high) (8*(e.j.s.B:ℤ)) L v := by
  have B := unitB e
  have wait : ∀ u ∈ Set.Icc s (s+9000*e.j.s.high), (e.j.data y u).kind = .latent →
      ∃ (L : Life e) (v : Time), Found e z s (s+9001*e.j.s.high) (8*(e.j.s.B:ℤ)) L v := by
    intro u hu lat
    have on' : e.j.present y u := ((installed g).present _ _).mpr (lat.trans_ne (by decide : Kind.latent ≠ .vac))
    have one : u+e.j.s.high ≤ s+9001*e.j.s.high := (add_le_add_left hu.2 _).trans_eq (by ring)
    have end' : s+9001*e.j.s.high+9000*e.j.s.high ≤ b := (show _ = _ by ring : s+9001*e.j.s.high+9000*e.j.s.high = s+18001*e.j.s.high).trans_le room
    obtain ⟨q,v,uq,uv,vu,qv,same,step⟩ := T.onward seed h on' ((one.trans le_self_add).trans end')
    have vs := vu.trans one
    have vb : v+9000*e.j.s.high ≤ b := (add_le_add_left vs _).trans end'
    have aq : a ≤ q := le_of_add_le_add_right (lo.trans (hu.1.trans uq))
    have av : a+e.j.s.high ≤ v := lo.trans (hu.1.trans uv.le)
    have bare := T.wakes seed ⟨aq,(qv.le.trans le_self_add).trans vb⟩ h (by rw [same]; exact lat) step ⟨le_self_add.trans av,le_self_add.trans vb⟩
    obtain ⟨L,F⟩ := T.settle seed h (le_self_add.trans av) vb ((add_le_add_left vs _).trans cap)
      fun t ht => (T.lives seed h bare av ht.1 (ht.2.trans vb)).1
    exact ⟨L,v,F.lo,hu.1.trans uv.le,vs,F.sound,F.close⟩
  by_cases some : ∃ u ∈ Set.Icc s (s+9000*e.j.s.high), (e.j.data y u).kind = .latent
  · obtain ⟨u,hu,lat⟩ := some
    exact wait u hu lat
  push Not at some
  have r1 : s+9000*e.j.s.high ≤ s+9001*e.j.s.high := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have r2 : s+9000*e.j.s.high ≤ b := le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) room
  have germ : (e.j.data y s).kind = .germ := noMembers seed g e y (T.place (y:=y) (h.trans (by omega))).2.2 s ((le_self_add.trans r2).trans T.cap)
    ⟨((installed g).present _ _).mp on,some s ⟨le_rfl,le_self_add⟩⟩
  obtain ⟨L,F⟩ := T.settle seed h (le_self_add.trans lo) r2 (le_trans (add_le_add_left le_self_add _) cap)
    fun t ht => T.dims seed h germ ht.1 (ht.2.trans r2) fun q hq => some q ⟨hq.1,hq.2.trans ht.2⟩
  exact ⟨L,s,F.lo,le_rfl,le_self_add,F.sound,F.close⟩

end Tender
/-- Near the station a home which is whole can be found close to any date. -/
theorem seedAt (seed : Seeded) (h : |z-camp e| ≤ 20*broad e) (after : (SelfOrg.start (installed g).plan e.j.n:Time) ≤ t)
    (cap : t + 20000*e.j.s.high + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) :
    ∃ (L : Life e) (a : Time), (↑(L.b+1):Time) ≤ a ∧ a ≤ t+20000*e.j.s.high ∧ t ≤ a+(37500*e.j.s.Q:ℕ)*e.j.s.high ∧ L.sound a ∧
      |L.c-z| ≤ 4*broad e := by
  have B := unitB e
  have H := high_one e
  have loc := stationLoc (installed g) e.j.n e.x e.j.w
  have mid : |z-e.x| ≤ 65*big (installed g).plan e.j.n := by
    change |camp e - e.x| ≤ 40*broad e at loc
    change _ ≤ 65*broad e
    have := abs_sub_le z (camp e) e.x
    linarith
  have capW : t+20000*e.j.s.high ≤ e.stop := le_self_add.trans cap
  by_cases all : ∀ u ∈ Set.Icc t (t+20000*e.j.s.high), ∀ x, |x-z| ≤ 16*(e.j.s.B:ℤ) → (e.j.data x u).kind = .germ →
      (e.j.data x u).core.val.age.val < 60000000
  · have T : Tender e z t (t+20000*e.j.s.high) := ⟨mid,capW,all⟩
    have s1 : t+e.j.s.high ≤ t+20000*e.j.s.high := add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
    have wide : |z-camp e| ≤ 36*broad e := h.trans (by
      have : 0 < broad e := by change 0 < big _ _; omega
      omega)
    obtain ⟨y,near',on⟩ := stationCover seed (y:=z) wide (after.trans le_self_add) (s1.trans capW)
    obtain ⟨L,v,F⟩ := T.found seed (near'.le.trans (by omega)) on le_rfl
      (by
        rw [add_assoc]
        refine add_le_add_right ?_ _
        rw [show e.j.s.high+18001*e.j.s.high = 18002*e.j.s.high by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) zero_le) (by
        refine le_trans (add_le_add_left ?_ _) cap
        rw [add_assoc]
        refine add_le_add_right ?_ _
        rw [show e.j.s.high+9001*e.j.s.high = 9002*e.j.s.high by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) zero_le)
    refine ⟨L,v,F.lo,F.upto.trans ?_,(le_self_add.trans F.from').trans le_self_add,F.sound,F.close.trans (by change _ ≤ 4*big _ _; omega)⟩
    rw [add_assoc]
    refine add_le_add_right ?_ _
    rw [show e.j.s.high+9001*e.j.s.high = 9002*e.j.s.high by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  push Not at all
  obtain ⟨u,hu,x,close,germ,old⟩ := all
  obtain ⟨c,k,home,at',on⟩ := ownRoot (x:=x) (by rw [abs_le] at close mid ⊢; omega) germ
  have old' : 60000000 ≤ (face e c k u).age := by
    rw [at'] at old; exact old
  obtain ⟨L,a,v,rfl,tr⟩ := census seed home ((add_le_add_left hu.2 _).trans cap) on old'
  have width : (L.tag a).width ≤ 5*e.j.s.Q := by
    have : (L.tag a).width = (col e.j L.c L.m.val a).core.val.size.val := stampWidth _
    rw [this]
    exact Nat.lt_succ_iff.mp (col e.j L.c L.m.val a).core.val.size.isLt
  refine ⟨L,a,tr.lo,tr.before.trans hu.2,hu.1.trans (tr.soon.trans ?_),tr.sound,?_⟩
  · refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (by omega : 7500*(L.tag a).width ≤ 37500*e.j.s.Q)
  · have B0 : (0:ℤ) < e.j.s.B := B.1
    have bigQ : (broad e:ℤ) = (e.j.s.Q:ℤ)*e.j.s.B := by exact_mod_cast (limits e.j.s).1
    have pk := k.property
    rw [Set.mem_Ico] at pk
    have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
    have eq : L.c - z = (x-z) - (k.val-center e.j.s)*e.j.s.B := by rw [at']; unfold body; ring
    have a1 : |(k.val-center e.j.s)*(e.j.s.B:ℤ)| ≤ 3*broad e := by
      rw [abs_mul,abs_of_pos B0,bigQ,←mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ B0.le
      rw [abs_le]; omega
    have B2 : 23*(e.j.s.B:ℤ) ≤ broad e := B.2
    rw [eq]
    rw [abs_le] at a1 close ⊢
    constructor <;> linarith [a1.1,a1.2,close.1,close.2]

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.seedAt
