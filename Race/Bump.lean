module

public import Race.Refill

/-! §§14.6, 17.2, 17.5, 21.12. The front at one place. A bidder whose place stays empty erases one shifted cell after
the other, each within 2p₁+9 periods. Each new one lies strictly further off and has a new issuer. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {w x y z : ℤ} {T a b d q s t u v : Time} {r : Bool} {L : ℕ}

namespace Press
variable (P : Press e y z r L a b T) (seed : Seeded)
include P seed

/-- A newborn blocking cell is erased. -/
theorem fresh (off : y ≠ Ten.shift z (!r) e.j.s.B) (ok : ∀ s ∈ Set.Icc a b, Seventeen.settled ((e.j.data z s).req (!r)))
    (from₀ : a ≤ t) (room : t+(2*p₁+4:ℕ)*e.j.s.high ≤ b) (born : Ten.birth e.j.M.L e.j.h y t) :
    ∃ u, t < u ∧ u ≤ t+(2*p₁+4:ℕ)*e.j.s.high ∧ ¬e.j.present y u ∧ (∀ s ∈ Set.Ico t u, e.j.present y s) ∧ rested e y u ∧
      ∀ s ∈ Set.Ico t u, s < t+e.j.s.high ∨ u ≤ s+e.j.s.high ∨ (e.j.data y s).kind = .germ := by
  have sum : t+(2*p₁+4:ℕ)*e.j.s.high = t+e.j.s.high+(2*p₁+1+2:ℕ)*e.j.s.high := by push_cast; ring
  have one : t+e.j.s.high ≤ b := (le_self_add.trans_eq sum.symm).trans room
  have near' := P.dyed.nearby ((aside P.side).trans (by have := unitB e; omega))
  obtain ⟨sw,lat,clean,_⟩ := firstInput seed near' (((le_self_add.trans one).trans P.cap).trans P.dyed.cap) born
  obtain ⟨q,v,tq,qv,vt,swv,day,eq,here,all,_,step⟩ := P.turn seed from₀ one born.1 sw
  obtain ⟨germ,left⟩ := (P.call seed day here off step (ok q day)).2.1 (by rw [eq]; exact lat) (by rw [eq]; exact clean)
  have more : v+(2*p₁+1+2:ℕ)*e.j.s.high ≤ t+(2*p₁+4:ℕ)*e.j.s.high := (add_le_add_left vt _).trans_eq sum.symm
  obtain ⟨u,vu,uv,no,rest,old,hot⟩ := P.wear seed off ok (2*p₁+1) v (day.1.trans qv.le) (more.trans room) germ swv left
  refine ⟨u,(tq.trans qv).trans vu,uv.trans more,no,fun s hs => ?_,old,fun s hs => ?_⟩
  · rcases lt_or_ge s v with h|h
    · exact all s ⟨hs.1,h⟩
    · exact rest s ⟨h,hs.2⟩
  · rcases lt_or_ge s v with h|h
    · exact .inl (h.trans_le vt)
    · exact .inr (hot s ⟨h,hs.2⟩)

/-- Any blocking cell is erased. -/
theorem any (off : y ≠ Ten.shift z (!r) e.j.s.B) (ok : ∀ s ∈ Set.Icc a b, Seventeen.settled ((e.j.data z s).req (!r)))
    (from₀ : a ≤ t) (room : t+(2*p₁+5:ℕ)*e.j.s.high ≤ b) (on : e.j.present y t) :
    ∃ u, t < u ∧ u ≤ t+(2*p₁+5:ℕ)*e.j.s.high ∧ ¬e.j.present y u ∧ ∀ s ∈ Set.Ico t u, e.j.present y s := by
  by_contra! no
  have hp : 0 < e.j.s.high := by exact_mod_cast e.j.M.P.pos.trans_le e.j.M.P.ordered
  have near' := P.dyed.nearby ((aside P.side).trans (by have := unitB e; omega))
  have day₀ : t ≤ b := le_self_add.trans room
  have checks := dayGuard (y:=y) (t:=t) e.waiting.1 near'.inside ((((day₀.trans P.cap).trans P.dyed.cap).trans e.time).trans le_self_add)
  obtain ⟨v₀,next,vt₀⟩ := nextAt on checks
  have small (n : ℕ) (hn : n ≤ 2*p₁+5) : t+(n:ℕ)*e.j.s.high ≤ t+(2*p₁+5:ℕ)*e.j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) zero_le) _
  have sum : t+(2*p₁+5:ℕ)*e.j.s.high = t+e.j.s.high+(2*p₁+4:ℕ)*e.j.s.high := by push_cast; ring
  have before : ∀ s ∈ Set.Ico t v₀, e.j.present y s := fun s hs =>
    (congrArg e.j.M.L.present (Fourteen.throughout e.j.ground.regular.right next hs.1 hs.2)).mpr on
  have vt₀' : v₀ ≤ t+e.j.s.high := vt₀
  have later : v₀+(2*p₁+4:ℕ)*e.j.s.high ≤ t+(2*p₁+5:ℕ)*e.j.s.high := (add_le_add_left vt₀' _).trans_eq sum.symm
  have on₀ : e.j.present y v₀ := by
    by_contra bad
    obtain ⟨s,hs,k⟩ := no v₀ next.1 (le_self_add.trans later) bad
    exact k (before s hs)
  have a₀ : a ≤ v₀ := from₀.trans next.1.le
  have join {v u : Time} (tv : t < v) (vu : v < u) (cap : u ≤ t+(2*p₁+5:ℕ)*e.j.s.high) (gone : ¬e.j.present y u)
      (one : ∀ s ∈ Set.Ico t v, e.j.present y s) (two : ∀ s ∈ Set.Ico v u, e.j.present y s) : False := by
    obtain ⟨s,hs,k⟩ := no u (tv.trans vu) cap gone
    rcases lt_or_ge s v with h|h
    · exact k (one s ⟨hs.1,h⟩)
    · exact k (two s ⟨h,hs.2⟩)
  have step₁ : v₀+e.j.s.high ≤ v₀+(2*p₁+4:ℕ)*e.j.s.high :=
    add_le_add_right (le_mul_of_one_le_left' (by exact_mod_cast (by omega : 1 ≤ 2*p₁+4))) _
  have step₂ : v₀+(2*p₁+1+2:ℕ)*e.j.s.high ≤ v₀+(2*p₁+4:ℕ)*e.j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2*p₁+1+2 ≤ 2*p₁+4)) zero_le) _
  have mild := (P.loose v₀ ⟨a₀,(le_self_add.trans later).trans room⟩ on₀).here
  have germCase (old : (e.j.data y v₀).kind = .germ) : False := by
    obtain ⟨u,vu,uv,gone,rest,_,_⟩ := P.wear seed off ok (2*p₁+1) v₀ a₀ ((step₂.trans later).trans room) old next.2.1
      (Fourteen.range _ (by decide)).2
    exact join next.1 vu ((uv.trans step₂).trans later) gone before rest
  rcases mild with lat|⟨germ,_⟩
  swap
  · exact germCase germ
  by_cases dead : (e.j.data y v₀).death.dying = true
  · obtain ⟨u,vu,uv,gone,rest⟩ := P.drop seed off ok a₀ ((step₁.trans later).trans room) ⟨lat,dead⟩ next.2.1
    exact join next.1 vu ((uv.trans step₁).trans later) gone before rest
  obtain ⟨q,v,tq,qv,vt,swv,day,eq,here,all,_,step⟩ := P.turn seed a₀ ((step₁.trans later).trans room) on₀ next.2.1
  obtain ⟨germ,left⟩ := (P.call seed day here off step (ok q day)).2.1 (by rw [eq]; exact lat)
    (by rw [eq]; exact Bool.eq_false_iff.mpr dead)
  have sum' : v₀+(2*p₁+4:ℕ)*e.j.s.high = v₀+e.j.s.high+(2*p₁+1+2:ℕ)*e.j.s.high := by push_cast; ring
  have more : v+(2*p₁+1+2:ℕ)*e.j.s.high ≤ t+(2*p₁+5:ℕ)*e.j.s.high :=
    ((add_le_add_left vt _).trans_eq sum'.symm).trans later
  obtain ⟨u,vu,uv,gone,rest,_,_⟩ := P.wear seed off ok (2*p₁+1) v (day.1.trans qv.le) (more.trans room) germ swv left
  refine join (next.1.trans (tq.trans qv)) vu (uv.trans more) gone (fun s hs => ?_) rest
  rcases lt_or_ge s v₀ with h|h
  · exact before s ⟨hs.1,h⟩
  · exact all s ⟨h,hs.2⟩

end Press

/-- The bidder z of size L waits during [a,b] beside its empty place, and all cells of the strip lose to it. -/
structure Queue (e : Round g) (z : ℤ) (r : Bool) (L : ℕ) (a b T : Time) : Prop where
  dyed : Dyed e z T
  cap : b ≤ T
  late : 2*e.j.s.high ≤ a
  posts : ∀ t ∈ Set.Icc a b, Posts (e.j.data z t) r L
  void : ∀ t ∈ Set.Icc a b, ¬e.j.present (pitch e z r) t
  loose : ∀ t ∈ Set.Icc a b, ∀ y, Seventeen.strip (pitch e z r) e.j.s.B (!r) y → e.j.present y t → Loose e y z r L t

namespace Queue
variable (S : Queue e z r L a b T) (seed : Seeded)
include S

theorem press (hy : Seventeen.strip (pitch e z r) e.j.s.B (!r) y) (from₀ : a ≤ s) : Press e y z r L s b T where
  dyed := S.dyed
  cap := S.cap
  side := by have := unitB e; cases r <;> simp [Seventeen.strip,pitch,Ten.shift,Ten.nearSide] at hy ⊢ <;> omega
  posts t h := S.posts t ⟨from₀.trans h.1,h.2⟩
  loose t h on := S.loose t ⟨from₀.trans h.1,h.2⟩ y hy on

theorem off (hy : Seventeen.strip (pitch e z r) e.j.s.B (!r) y) : y ≠ Ten.shift z (!r) e.j.s.B := by
  cases r <;> simp [Seventeen.strip,pitch,Ten.shift] at hy ⊢ <;> omega

include seed in
theorem ok : ∀ s ∈ Set.Icc (a+612*e.j.s.high) b, Seventeen.settled ((e.j.data z s).req (!r)) := fun _s hs =>
  asked (a:=a) seed S.dyed (hs.2.trans S.cap) (fun q hq => S.posts q ⟨hq.1,hq.2.trans hs.2⟩)
    (fun q hq => S.void q ⟨hq.1,hq.2.trans hs.2⟩) hs.1

include seed in
/-- Within five periods the strip is occupied. -/
theorem fill (from₀ : a+612*e.j.s.high ≤ u) (room : u+5*e.j.s.high ≤ b) :
    ∃ v ∈ Set.Icc u (u+5*e.j.s.high), ∃ x, Seventeen.strip (pitch e z r) e.j.s.B (!r) x ∧ e.j.present x v := by
  have au : a ≤ u := le_self_add.trans from₀
  have A : Asks e z r u b T := ⟨S.dyed,S.cap,fun t h => by
    rw [(S.posts t ⟨au.trans h.1,h.2⟩).germ]; decide,fun t h => S.ok seed t ⟨from₀.trans h.1,h.2⟩⟩
  obtain ⟨v,hv,x,site,on⟩ := A.fill (S.late.trans au) room
  refine ⟨v,hv,x,site.resolve_left fun h => ?_,on⟩
  exact S.void v ⟨au.trans hv.1,hv.2.trans room⟩ (h ▸ on)

include seed in
/-- The first shifted cell born after the wait. -/
theorem first (from₀ : a+612*e.j.s.high ≤ t) (room : t+(2*p₁+10:ℕ)*e.j.s.high ≤ b) :
    ∃ v x, t ≤ v ∧ v ≤ t+(2*p₁+10:ℕ)*e.j.s.high ∧ Seventeen.strip (pitch e z r) e.j.s.B (!r) x ∧
      Ten.birth e.j.M.L e.j.h x v := by
  have regular := e.j.ground.regular
  have sum : t+(2*p₁+10:ℕ)*e.j.s.high = t+(2*p₁+5:ℕ)*e.j.s.high+5*e.j.s.high := by push_cast; ring
  have five : t+5*e.j.s.high ≤ t+(2*p₁+10:ℕ)*e.j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 5 ≤ 2*p₁+10)) zero_le) _
  by_cases ex : ∃ y, Seventeen.strip (pitch e z r) e.j.s.B (!r) y ∧ e.j.present y t
  · obtain ⟨y,hy,on⟩ := ex
    have P := S.press hy (le_self_add.trans from₀)
    have P' : Press e y z r L (a+612*e.j.s.high) b T := S.press hy le_self_add
    obtain ⟨u,tu,ut,gone,rest⟩ := P'.any seed (S.off hy) (S.ok seed) from₀
      ((le_self_add.trans_eq sum.symm).trans room) on
    have more : u+5*e.j.s.high ≤ t+(2*p₁+10:ℕ)*e.j.s.high := (add_le_add_left ut _).trans_eq sum.symm
    obtain ⟨v,hv,x,hx,here⟩ := S.fill seed (from₀.trans tu.le) (more.trans room)
    obtain ⟨w,uw,wv,born⟩ := Seventeen.next_obstacle regular hy hx tu hv.1 (fun s lo hi => rest s ⟨lo,hi⟩) gone here
    exact ⟨w,x,tu.le.trans uw,wv.trans (hv.2.trans more),hx,born⟩
  · push Not at ex
    obtain ⟨v,hv,x,hx,here⟩ := S.fill seed from₀ (five.trans room)
    obtain ⟨w,tw,wv,born,_⟩ := Seventeen.first_birth regular hv.1 (ex x hx) here
    exact ⟨w,x,tw.le,wv.trans (hv.2.trans five),hx,born⟩

include seed in
/-- One round: the shifted cell x born at t is erased, and the next one lies strictly further off. -/
theorem round (from₀ : a+612*e.j.s.high ≤ t) (room : t+(2*p₁+9:ℕ)*e.j.s.high ≤ b)
    (hx : Seventeen.strip (pitch e z r) e.j.s.B (!r) x) (born : Ten.birth e.j.M.L e.j.h x t) :
    ∃ u v y, t < u ∧ u ≤ v ∧ v ≤ u+5*e.j.s.high ∧ v ≤ t+(2*p₁+9:ℕ)*e.j.s.high ∧ (∀ s ∈ Set.Ico t u, e.j.present x s) ∧ ¬e.j.present x u ∧
      Press.rested e x u ∧ (∀ s ∈ Set.Ico t u, s < t+e.j.s.high ∨ u ≤ s+e.j.s.high ∨ (e.j.data x s).kind = .germ) ∧ Seventeen.strip (pitch e z r) e.j.s.B (!r) y ∧ Ten.birth e.j.M.L e.j.h y v ∧
      (if r then y < x else x < y) ∧ ∃ q d, q < v ∧ d+2*e.j.s.high ≤ q ∧ v ≤ d+10*e.j.s.high ∧
        (e.j.issuer.fields (e.j.h (Ten.shift y (!r) e.j.s.B) q)).creating r = true ∧
        ∀ s ∈ Set.Icc d v, e.j.present (Ten.shift y (!r) e.j.s.B) s := by
  have regular := e.j.ground.regular
  have sum : t+(2*p₁+9:ℕ)*e.j.s.high = t+(2*p₁+4:ℕ)*e.j.s.high+5*e.j.s.high := by push_cast; ring
  have P : Press e x z r L (a+612*e.j.s.high) b T := S.press hx le_self_add
  obtain ⟨u,tu,ut,gone,rest,old,hot⟩ := P.fresh seed (S.off hx) (S.ok seed) from₀
    ((le_self_add.trans_eq sum.symm).trans room) born
  have more : u+5*e.j.s.high ≤ t+(2*p₁+9:ℕ)*e.j.s.high := (add_le_add_left ut _).trans_eq sum.symm
  obtain ⟨v,hv,y,hy,here⟩ := S.fill seed (from₀.trans tu.le) (more.trans room)
  obtain ⟨w,uw,wv,birth⟩ := Seventeen.next_obstacle regular hx hy tu hv.1 (fun s lo hi => rest s ⟨lo,hi⟩) gone here
  have capW := hv.2.trans more
  have six : w ≤ u+6*e.j.s.high := (wv.trans hv.2).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have back (s : Time) (hs : u ≤ s+8*e.j.s.high) : a ≤ s := by
    have k : a+604*e.j.s.high+8*e.j.s.high ≤ s+8*e.j.s.high := by
      refine Eq.trans_le ?_ ((from₀.trans tu.le).trans hs); ring
    exact le_self_add.trans (le_of_add_le_add_right k)
  obtain ⟨far,more'⟩ := displaced S.dyed (((wv.trans capW).trans room).trans S.cap) hx hy old uw six
    (fun s lo hi => ((installed g).present _ _).mpr ((S.posts s ⟨back s lo,hi.trans ((wv.trans capW).trans room)⟩).germ.trans_ne
      (by decide : Kind.germ ≠ .vac))) birth
  exact ⟨u,w,y,tu,uw,wv.trans hv.2,wv.trans capW,rest,gone,old,hot,hy,birth,far,more'⟩

include seed in
/-- A second shifted cell would need a cell behind it that was born in sight of the first one and asked at once. Such a
request waits for 603 calls (§17.2). So the place is taken after at most 4p₁+631 periods. -/
theorem ends (room : a+(4*p₁+631:ℕ)*e.j.s.high ≤ b) : False := by
  have regular := e.j.ground.regular
  have B := unitB e
  have hp : 0 < e.j.s.high := by exact_mod_cast e.j.M.P.pos.trans_le e.j.M.P.ordered
  have sum : a+(4*p₁+631:ℕ)*e.j.s.high = a+612*e.j.s.high+(2*p₁+10:ℕ)*e.j.s.high+(2*p₁+9:ℕ)*e.j.s.high := by push_cast; ring
  obtain ⟨t,x,at',ta,hx,born⟩ := S.first seed le_rfl ((le_self_add.trans_eq sum.symm).trans room)
  have room' : t+(2*p₁+9:ℕ)*e.j.s.high ≤ b := ((add_le_add_left ta _).trans_eq sum.symm).trans room
  obtain ⟨u,v,y,tu,uv,vu,vt,stay,gone,_,hot,hy,_,far,q,d,qv,dq,vd,req,stand⟩ := S.round seed at' room' hx born
  have aT : a ≤ t := le_self_add.trans at'
  have t0 : a < t := (lt_add_of_pos_right a (by positivity)).trans_le at'
  have late : e.j.s.high < t := ((le_mul_of_one_le_left' (by norm_num)).trans S.late).trans_lt t0
  have tb : t ≤ b := le_self_add.trans room'
  have issued := strip_issued S.dyed (tb.trans S.cap) hx t0 late (fun s hs => ((installed g).present _ _).mpr
    ((S.posts s ⟨hs.1,hs.2.trans tb⟩).germ.trans_ne (by decide : Kind.germ ≠ .vac))) born
  have mine := Seventeen.coexists issued
  have empty : ¬e.j.present (Ten.shift y (!r) e.j.s.B) t := by
    intro bad
    cases r
    · have k := regular.legal t _ _ mine bad
      change x+(e.j.s.B:ℤ) < y+e.j.s.B → x+(e.j.s.B:ℤ)+e.j.s.B ≤ y+e.j.s.B at k
      simp [Seventeen.strip,pitch,Ten.shift] at hx hy far
      have := k (by omega)
      omega
    · have k := regular.legal t _ _ bad mine
      change y-(e.j.s.B:ℤ) < x-e.j.s.B → y-(e.j.s.B:ℤ)+e.j.s.B ≤ x-e.j.s.B at k
      simp [Seventeen.strip,pitch,Ten.shift] at hx hy far
      have := k (by omega)
      omega
  have vb := vt.trans room'
  have nearY : |Ten.shift y (!r) e.j.s.B-z| ≤ 6*(e.j.s.B:ℤ) := by
    rw [abs_le]; cases r <;> simp [Seventeen.strip,pitch,Ten.shift] at hy ⊢ <;> omega
  have checks : ∀ s, s ≤ v → Fourteen.guard e.j.M e.j.h (Ten.shift y (!r) e.j.s.B) s true := fun s hi =>
    dayGuard e.waiting.1 (S.dyed.nearby nearY).inside ((((hi.trans vb).trans S.cap).trans S.dyed.cap).trans e.time |>.trans le_self_add)
  have dq' : d ≤ q := le_self_add.trans dq
  have on := stand q ⟨dq',qv.le⟩
  have tq : t < q := by
    by_contra bad
    push Not at bad
    exact empty (stand t ⟨dq'.trans bad,tu.le.trans uv⟩)
  obtain ⟨c,tc,cq,birth,sw,life⟩ := Seventeen.last_birth regular tq.le empty on
  have w : Fourteen.IntervalChecks e.j.M e.j.h (Ten.shift y (!r) e.j.s.B) c q :=
    ⟨e.j.ok.2,regular.right,regular.finite,life,fun _ _ k => checks _ (k.trans qv.le)⟩
  obtain ⟨k,p,test⟩ := Stage.late_valid (late.trans tc) (w.checks _ le_rfl cq) birth
  obtain ⟨_,fresh,_⟩ := birth.2
  have cool := (e.j.fills.start k _ (by rwa [left_unique p fresh]) birth.1 test).2.2 r
  obtain ⟨seven,paid⟩ := Seventeen.born_debt e.j.issuer r w cq sw req cool
  -- the call which ends three periods after that birth has read the first cell
  have cv : c < v := cq.trans_lt qv
  have low : 2*e.j.s.high ≤ 3*e.j.s.low := (limits e.j.s).2.2.2.2
  have sixteen : c+10*e.j.s.high ≤ q := by
    refine (add_le_add_right ?_ _).trans paid
    have : 5*(2*e.j.s.high) ≤ 5*(3*e.j.s.low) := mul_le_mul_of_nonneg_left low zero_le
    calc 10*e.j.s.high = 5*(2*e.j.s.high) := by ring
      _ ≤ 5*(3*e.j.s.low) := this
      _ = 15*e.j.s.low := by ring
      _ ≤ 16*e.j.s.low := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have three : c+3*e.j.s.high ≤ q :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans sixteen
  have back {s : Time} (h : c+3*e.j.s.high ≤ s+2*e.j.s.high) : c+e.j.s.high ≤ s := by
    refine le_of_add_le_add_right (a:=2*e.j.s.high) (Eq.trans_le ?_ h); ring
  have back' {s : Time} (h : c+3*e.j.s.high ≤ s+e.j.s.high) : c ≤ s :=
    le_self_add.trans (back (h.trans (add_le_add_right (le_mul_of_one_le_left' (by norm_num : (1:Time) ≤ 2)) _)))
  obtain ⟨m,_,mT,act⟩ := Fourteen.last_read (x:=Ten.shift y (!r) e.j.s.B) (t:=c+3*e.j.s.high) e.j.ok.2 regular.right
    regular.finite (fun s i f => life s (back' f) (i.trans three)) (fun s i _ => checks s (i.trans (three.trans qv.le)))
    ((le_mul_of_one_le_left' (by norm_num : (1:Time) ≤ 3)).trans le_add_self)
  have cm : c+e.j.s.high ≤ m := back mT.le
  have posL : 0 < e.j.M.P.lower/4 := by have := e.j.M.P.pos; positivity
  have mc : m < c+3*e.j.s.high := (lt_add_of_pos_right m posL).trans_le (by assumption)
  have delay : q < c+603*e.j.s.low := by
    have tc' : t+(2*p₁+9:ℕ)*e.j.s.high ≤ c+400*e.j.s.high :=
      add_le_add tc.le (mul_le_mul_of_nonneg_right (by exact_mod_cast (by decide : 2*p₁+9 ≤ 400)) zero_le)
    have : 400*e.j.s.high ≤ 603*e.j.s.low := by
      calc 400*e.j.s.high = 200*(2*e.j.s.high) := by ring
        _ ≤ 200*(3*e.j.s.low) := mul_le_mul_of_nonneg_left low zero_le
        _ = 600*e.j.s.low := by ring
        _ ≤ 603*e.j.s.low := mul_le_mul_of_nonneg_right (by norm_num) zero_le
    exact (qv.trans_le vt).trans_le (tc'.trans (add_le_add_right this _))
  have vac := Seventeen.blind e.j.issuer r w sw req delay low seven (le_self_add.trans cm) mc three
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) act
  -- at that call the first cell is a germ in sight
  have tm : t+e.j.s.high ≤ m := (add_le_add_left tc.le _).trans cm
  have mu : m+e.j.s.high < u := by
    have k : c+3*e.j.s.high+e.j.s.high+5*e.j.s.high < u+5*e.j.s.high := by
      refine lt_of_le_of_lt ?_ (qv.trans_le vu)
      refine Eq.trans_le ?_ ((add_le_add_right (mul_le_mul_of_nonneg_right (show (9:Time) ≤ 10 by norm_num) zero_le) _).trans sixteen)
      ring
    exact (add_lt_add_left mc _).trans (lt_of_add_lt_add_right k)
  have germ : (e.j.data x m).kind = .germ :=
    ((hot m ⟨le_self_add.trans tm,(le_self_add.trans_lt mu)⟩).resolve_left tm.not_gt).resolve_left mu.not_ge
  have nearX : |x-z| ≤ 4*(e.j.s.B:ℤ) := by
    rw [abs_le]; cases r <;> simp [Seventeen.strip,pitch,Ten.shift] at hx <;> omega
  have side : Ten.nearSide e.j.s.B (Ten.shift y (!r) e.j.s.B) r x := by
    cases r <;> simp [Seventeen.strip,pitch,Ten.shift,Ten.nearSide] at hx hy far ⊢ <;> omega
  have view := (S.dyed.sees nearX side ((mc.le.trans (three.trans qv.le)).trans (vb.trans S.cap))
    (life m (le_self_add.trans cm) (mc.le.trans three)) (by rw [germ]; decide)).1
  have vac' : ((sight e.j (Ten.shift y (!r) e.j.s.B) m).side r).2.kind = .vac := vac
  rw [view,germ] at vac'
  exact Kind.noConfusion vac'

end Queue
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase

#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Queue.ends
