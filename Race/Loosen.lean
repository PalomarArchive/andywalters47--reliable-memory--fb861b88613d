module

public import Race.Unfull

/-! §21.11. What stands beside a bidder: it loses, or it shows a home which is close to a boundary of its stage, or one
which has more digits, or as many and the bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r D : Bool} {a b s t u T : Time} {L : Life e} {v w : ℕ}

/-- The large constant, chosen first of all. -/
theorem vast (g : Goal) : 2^1000 ≤ (installed g).plan.R := by
  have one := g.property
  have r := (rate_bounds g.val (installed g).plan one).2.1
  have enough : Lift21.speed * SelfOrg.rate g.val (installed g).plan ≤ ((installed g).plan.a:ℝ)^2 := Assembly.receiver.enough g
  obtain ⟨X,hX⟩ : ∃ X : ℕ, X = 2^1000 := ⟨_,rfl⟩
  have big : (X:ℝ)^2 ≤ Lift21.spare := by
    unfold Lift21.spare
    rw [hX,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) ((by norm_num : 1000*2 ≤ 2^11).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  rw [←hX]
  have pos : (0:ℝ) ≤ (X:ℝ)^2 := by positivity
  have fast : (X:ℝ)^2 ≤ Lift21.speed := by
    unfold Lift21.speed
    have : (0:ℝ) ≤ 2306*Lift21.ticks := by positivity
    linarith
  have sq : (X:ℝ)^2 ≤ ((installed g).plan.a:ℝ)^2 := (fast.trans (le_mul_of_one_le_right (pos.trans fast) r)).trans enough
  have a : (X:ℝ) ≤ (installed g).plan.a := le_of_sq_le_sq sq (Nat.cast_nonneg _)
  have : X ≤ (installed g).plan.a := by exact_mod_cast a
  exact this.trans (installed g).plan.bounded

/-- For the arithmetic. -/
theorem vast' (g : Goal) : 10^30 ≤ (installed g).plan.R :=
  (show 10^30 ≤ 2^100 by norm_num).trans ((Nat.pow_le_pow_right (by norm_num) (by norm_num)).trans (vast g))

/-- Around a cell of a home in the window the row is known. -/
theorem housed.around (home : housed e c) (k : Address e.j.s) (z : ℤ) (h : |z-body e.j c k.val| ≤ 2*(e.j.M.B:ℤ)) :
    coreGuard (installed g).plan e.j.n e.x z := by
  have wide : 23*(e.j.M.B:ℤ) ≤ big (installed g).plan e.j.n := by
    exact_mod_cast (Eleven.step (installed g).plan.large e.j.n).bigW
  have space := home k
  unfold near at space
  rw [abs_le] at h
  rw [coreGuard,abs_le]
  omega

/-- A center which is born begins the first stage, with size 1 and the bit 0. -/
theorem madeNovice (seed : Seeded) (room : roomy e c) (cap : t ≤ e.stop) (on : here e c i t) (before : u ≤ t)
    (step : Follows (atCol e.j c i.val u) (col e.j c i.val t)) (lat : (col e.j c i.val u).kind = .latent) (zero : dist e.j i = 0) :
    (face e c i t).start = 0 ∧ (face e c i t).stop = e.j.s.plan.R ∧ (face e c i t).size = 1 ∧ (face e c i t).bit = false := by
  have empty : ¬(atCol e.j c i.val u).center.2.kind.live := fun h => h.2 lat
  have copy : (col e.j c i.val t).core.val = (change (atCol e.j c i.val u)).core.val :=
    step.activation empty (by rw [show (col e.j c i.val t).kind = .germ from on.1]; decide)
  have germ : (change (atCol e.j c i.val u)).kind = .germ := step.kind.symm.trans on.1
  have goal (z : Cell e.j.s) (h : (col e.j c i.val t).core.val = z) (h1 : z.stageStart.val = 0)
      (h2 : z.stageEnd.val = e.j.s.plan.R) (h3 : z.size.val = 1) (h4 : z.dominant = false) :
      (face e c i t).start = 0 ∧ (face e c i t).stop = e.j.s.plan.R ∧ (face e c i t).size = 1 ∧ (face e c i t).bit = false := by
    unfold face
    dsimp only
    rw [h]; exact ⟨h1,h2,h3,h4⟩
  have wake := change_latent _ step.clean lat
  generalize change (atCol e.j c i.val u) = x at wake germ copy
  cases wake with
  | start =>
    refine goal _ copy rfl ?_ rfl rfl
    change 0 + e.j.s.plan.R*1 = _
    rw [Nat.zero_add,Nat.mul_one]
  | hold => exact False.elim (Kind.noConfusion (lat.symm.trans germ))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from germ))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from germ))
  | expand r k z slot v a h f =>
    exfalso
    change k = .germ at germ
    subst germ
    rcases v with ⟨_,m,y,w⟩|⟨g',f',_⟩
    swap
    · cases g' <;> exact Kind.noConfusion f'
    have spot : z.val = i.val := by
      have := on.2
      change (col e.j c i.val t).core.val.addr.val = i.val at this
      rw [copy] at this; exact this
    have near : ((atCol e.j c i.val u).side r).2.core.val.addr.val = z.val + sign r := by
      rw [slot]
      exact (sub_add_cancel _ _).symm
    rw [spot] at near
    have side := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=u) a near
    let l : Address e.j.s := ((atCol e.j c i.val u).side r).2.core.val.addr
    have wish : (col e.j c l.val u).sprout.wish (!r) = .germ := by rw [side]; exact y
    have there : here e c l u := by
      refine ⟨?_,?_⟩
      · change (col e.j c l.val u).kind = .germ
        rw [side]; exact m
      · change (col e.j c l.val u).core.val.addr.val = l.val
        rw [side]
    have way := (wishDue seed (room l) (before.trans cap) there.1 wish).2
    have pos : l.val = i.val + sign r := near
    have label : (col e.j c l.val u).core.val.addr.val = l.val := there.2
    change (|(col e.j c l.val u).core.val.addr.val - center e.j.s|).toNat = 0 ∨
      (!r) = decide (center e.j.s < (col e.j c l.val u).core.val.addr.val) at way
    rw [label] at way
    unfold dist at zero
    cases r <;> simp [sign] at pos way <;> omega

/-- A young center is in its first stage, of size 1, with the bit 0. -/
theorem novice (seed : Seeded) (home : housed e c) (cap : t ≤ e.stop) (on : here e c i t) (zero : dist e.j i = 0)
    (young : (face e c i t).age < 100000000) :
    (face e c i t).start = 0 ∧ (face e c i t).stop = e.j.s.plan.R ∧ (face e c i t).size = 1 ∧ (face e c i t).bit = false := by
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ e.stop → here e c i t → (face e c i t).age < 100000000 →
      (face e c i t).start = 0 ∧ (face e c i t).stop = e.j.s.plan.R ∧ (face e c i t).size = 1 ∧ (face e c i t).bit = false from this _ t rfl cap on young
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date cap on young
    obtain ⟨u,v,older,_,vt,_,_,_,step,_⟩ := lastCall (seed g e.j) (home i).inside cap on.1
    have less := older.trans_le (Nat.floor_mono vt)
    have ut : u ≤ t := by
      by_contra! no
      exact absurd (Nat.floor_mono no.le) (not_le.mpr less)
    change Follows (atCol e.j c i.val u) (col e.j c i.val t) at step
    by_cases was : (col e.j c i.val u).kind = .germ
    · obtain ⟨addr,_,_⟩ := captured step was on.1
      have hu : here e c i u := ⟨was,(congrArg Subtype.val addr).symm.trans on.2⟩
      have f := turns hu step on
      have low := f.low
      obtain ⟨h1,h2,h3,h4⟩ := ih _ (less.trans_eq date) u rfl (ut.trans cap) hu (by omega)
      obtain ⟨a1,a2⟩ := f.keep (by omega)
      refine ⟨a1.trans h1,a2.trans h2,?_,?_⟩
      · rcases f.size with ⟨_,x⟩|x
        · rw [h1,h2] at x; omega
        · exact x.trans h3
      · rcases f.bit with x|x|⟨_,⟨k,near',_,rfl⟩,_,_,x⟩
        · exact x.trans h4
        · omega
        · obtain rfl : k = i := Subtype.ext (by unfold dist at zero near'; omega)
          exact x.trans h4
    · have lat : (col e.j c i.val u).kind = .latent := by
        by_contra no
        by_cases vac : (col e.j c i.val u).kind = .vac
        · exact step.vacant vac (by rw [show (col e.j c i.val t).kind = .germ from on.1]; decide)
        · exact was (noMembers seed g e _ (home.roomy i) u (ut.trans cap) ⟨vac,no⟩)
      exact madeNovice seed home.roomy cap on ut step lat zero

/-- What does not lose to a bidder of size w: a cell of a home with more digits, or with as many and the bit; or of a home
close to a boundary. A cell of the full size is always one of those: `Life.unfull`. -/
def Strong (e : Round g) (y : ℤ) (s : Time) (w : ℕ) : Prop :=
  ∃ (L : Life e) (k : Address e.j.s) (a : Time) (v : ℕ), y = body e.j L.c k.val ∧ here e L.c k s ∧ Traced L k s a v ∧
    (sizeRank w < sizeRank (L.tag a).width ∨ L.edge a ∧ sizeRank w ≤ sizeRank (face e L.c k s).size + 1 ∨
      ¬L.edge a ∧ sizeRank w = sizeRank (L.tag a).width ∧ (face e L.c L.m a).bit = true)

/-- A live cell which is not strong loses. -/
theorem frail (seed : Seeded) (home : housed e c) (cap : s + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (on : here e c k s) (pos : 1 ≤ w)
    (wq : w ≤ 5*e.j.s.Q) (no : ¬Strong e (body e.j c k.val) s w) :
    Frail (e.j.data (body e.j c k.val) s) w ∧
      (10*(face e c k s).age + shiftCost (col e.j c k.val s).sprout < 10*(face e c k s).stop ∨ dwarf w (col e.j c k.val s).sprout) ∧
      (face e c k s).size < 5*e.j.s.Q := by
  have capS := le_self_add.trans cap
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  unfold Strong at no
  push Not at no
  have no1 := no
  have top : (face e c k s).size ≤ 5*e.j.s.Q := Nat.lt_succ_iff.mp (col e.j c k.val s).core.val.size.isLt
  have notFull : (face e c k s).size ≠ 5*e.j.s.Q → (face e c k s).size < 5*e.j.s.Q := lt_of_le_of_ne top
  have cost : shiftCost (col e.j c k.val s).sprout = 212925*dist e.j k := by
    have := center_eq (e:=e) on
    change 75*(p₂+1)*_ = _
    rw [this]; rfl
  rw [cost]
  have rankOne : sizeRank 1 = 1 := by
    have a : sizeRank 1 ≤ 1 := sizeRank_le.mpr (by norm_num)
    have b : ¬sizeRank 1 ≤ 0 := by rw [sizeRank_le]; norm_num
    omega
  rcases Nat.lt_or_ge (face e c k s).age 60000000 with young|old
  · have floor : 3*(e.j.s.plan.R*dist e.j k) ≤ 20*(face e c k s).age := by
      have h := ageFloor seed (y:=body e.j c k.val) (fun z hz => home.around k z hz) capS on.1
      have m := center_eq on
      change (centerDist (e.j.data (body e.j c k.val) s).sprout.toCell).toNat = _ at m
      rw [m] at h
      exact h
    have zero : dist e.j k = 0 := by
      by_contra pos
      have : e.j.s.plan.R*1 ≤ e.j.s.plan.R*dist e.j k := Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨h1,h2,h3,h4⟩ := novice seed home capS on zero (by omega)
    refine ⟨.inr ⟨on.1,.inr ⟨.inl ?_,?_⟩⟩,.inl (by rw [zero,h2]; omega),notFull (by have := (stages e.j.s).1; omega)⟩
    · change 10*(face e c k s).age + 40960*(face e c k s).size ≤ 9*(face e c k s).start + (face e c k s).stop
      rw [h1,h2,h3]; omega
    · change sizeRank (face e c k s).size < sizeRank w ∨ sizeRank (face e c k s).size ≤ sizeRank w ∧ (face e c k s).bit = false
      rw [h3,rankOne]
      exact .inr ⟨rankOne.symm.le.trans (sizeRank_mono pos),h4⟩
  obtain ⟨L,a,v,rfl,tr⟩ := census seed home cap on old
  have no := no1 L k a v rfl on tr
  have pos : 0 < (face e L.c k s).size := (strictStage seed g e _ (home.roomy k) s capS on.1).2.2.1
  by_cases dw : sizeRank (face e L.c k s).size + 1 < sizeRank w
  · exact ⟨.inr ⟨on.1,.inl ⟨pos,dw⟩⟩,.inr ⟨pos,dw⟩,notFull fun h => by
      rw [h] at dw; exact absurd (sizeRank_mono wq) (by omega)⟩
  obtain ⟨most,inner,no⟩ := no
  have inner : ¬L.edge a := fun h => absurd (inner h) (by omega)
  have no := no inner
  have edge := inner
  have pw := tr.phase.pos
  have pl := tr.phase.lo
  have ph := tr.phase.hi
  have ps := tr.phase.span
  have wide : 10^30*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v big
  have span := tr.span
  have gate : (L.tag a).gate = (L.tag a).start + e.j.s.plan.R*v/10 := by unfold Stamp.gate; rw [ps,Nat.add_sub_cancel_left]
  unfold Life.edge at inner
  push Not at inner
  obtain ⟨⟨i1,i2⟩,i3⟩ := inner
  rcases tr.shows with (h|h)|h|⟨h1,h2,h3,h4,h5,h6⟩
  · omega
  · omega
  · exact absurd h.2.2 (not_le.mpr (i3 h.1 (by omega)))
  have i3 := i3 (by omega)
  have small : (face e L.c k s).size = (L.tag a).width := by
    rw [h4]; split
    · rfl
    · exact (tr.phase.early (by omega)).symm
  refine ⟨.inr ⟨on.1,.inr ⟨?_,?_⟩⟩,.inl (by rw [h2]; omega),notFull fun h => ?_⟩
  · change 10*(face e L.c k s).age + 40960*(face e L.c k s).size ≤ 9*(face e L.c k s).start + (face e L.c k s).stop ∨
      9*(face e L.c k s).start + (face e L.c k s).stop + 40960*(face e L.c k s).size ≤ 10*(face e L.c k s).age
    rw [h1,h2]
    omega
  · change sizeRank (face e L.c k s).size < sizeRank w ∨ sizeRank (face e L.c k s).size ≤ sizeRank w ∧ (face e L.c k s).bit = false
    rw [h3]
    rw [small]
    by_cases up : sizeRank (L.tag a).width < sizeRank w
    · exact .inl up
    · exact .inr ⟨most,Bool.eq_false_iff.mpr (no (le_antisymm (not_lt.mp up) most))⟩
  · exact L.unfull seed tr.lo ((add_le_add_left tr.before _).trans cap) tr.sound edge (small.symm.trans h)

/-- Each germ cell of the window belongs to a home there. -/
theorem ownRoot {x : ℤ} (mid : |x - e.x| ≤ 66*big (installed g).plan e.j.n) (germ : (e.j.data x s).kind = .germ) :
    ∃ (c : ℤ) (k : Address e.j.s), housed e c ∧ x = body e.j c k.val ∧ here e c k s := by
  let k : Address e.j.s := (e.j.data x s).core.val.addr
  have B0 : (0:ℤ) < e.j.s.B := (unitB e).1
  have bigQ : (big (installed g).plan e.j.n:ℤ) = (e.j.s.Q:ℤ)*e.j.s.B := by exact_mod_cast (limits e.j.s).1
  have eq : x = body e.j (x - (k.val-center e.j.s)*e.j.s.B) k.val := by unfold body; ring
  refine ⟨x - (k.val-center e.j.s)*e.j.s.B,k,fun z' => ?_,eq,?_⟩
  · have h1 : body e.j (x - (k.val-center e.j.s)*e.j.s.B) z'.val = x + (z'.val-k.val)*e.j.s.B := by unfold body; ring
    have pz := z'.property
    have pk := k.property
    rw [Set.mem_Ico] at pz pk
    have a1 : |(z'.val-k.val)*(e.j.s.B:ℤ)| < 5*big (installed g).plan e.j.n := by
      rw [abs_mul,abs_of_pos B0,bigQ,←mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ B0
      rw [abs_lt]; omega
    rw [h1]
    unfold near
    rw [abs_lt] at a1
    rw [abs_le] at mid
    omega
  · refine ⟨?_,?_⟩
    ·
      rw [←eq]; exact germ
    ·
      rw [←eq]

/-- A young cell is a center. -/
theorem youngZero (seed : Seeded) (home : housed e c) (cap : s ≤ e.stop) (on : here e c k s) (young : (face e c k s).age < 60000000) :
    dist e.j k = 0 := by
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  have h := ageFloor seed (y:=body e.j c k.val) (fun z hz => home.around k z hz) cap on.1
  have m := center_eq on
  change (centerDist (e.j.data (body e.j c k.val) s).sprout.toCell).toNat = _ at m
  rw [m] at h
  change 3*(e.j.s.plan.R*dist e.j k) ≤ 20*(face e c k s).age at h
  by_contra pos
  have : e.j.s.plan.R*1 ≤ e.j.s.plan.R*dist e.j k := Nat.mul_le_mul_left _ (by omega)
  omega

/-- §21.11. The place beside a bidder is open, unless something strong stands there or next behind. -/
theorem loosen (seed : Seeded) (cap : s + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (pos : 1 ≤ w) (wq : w ≤ 5*e.j.s.Q) {y z : ℤ}
    (mid : |z - e.x| ≤ 65*big (installed g).plan e.j.n) (close : |y-z| ≤ 4*(e.j.s.B:ℤ)) (on : e.j.present y s)
    (addr : (e.j.data y s).kind = .germ → (e.j.data z s).sprout.addr.val ≠ (e.j.data y s).sprout.addr.val + sign r)
    (no : ∀ x, x = y ∨ Ten.nearSide e.j.s.B y (!r) x → ¬Strong e x s w) : Loose e y z r w s := by
  have B := unitB e
  have root (x : ℤ) (hx : |x-z| ≤ 6*(e.j.s.B:ℤ)) (germ : (e.j.data x s).kind = .germ) :
      ∃ (c : ℤ) (k : Address e.j.s), housed e c ∧ x = body e.j c k.val ∧ here e c k s :=
    ownRoot (by rw [abs_le] at mid hx ⊢; omega) germ
  have mild (x : ℤ) (hx : |x-z| ≤ 6*(e.j.s.B:ℤ)) (live : (e.j.data x s).kind.live) : (e.j.data x s).kind = .germ :=
    noMembers seed g e x (by unfold coreGuard; rw [abs_le] at mid hx ⊢; omega) s (le_self_add.trans cap) live
  have one (x : ℤ) (hx : |x-z| ≤ 6*(e.j.s.B:ℤ)) (at' : x = y ∨ Ten.nearSide e.j.s.B y (!r) x) (kind : (e.j.data x s).kind ≠ .vac) :
      Frail (e.j.data x s) w := by
    by_cases lat : (e.j.data x s).kind = .latent
    · exact .inl lat
    obtain ⟨c,k,home,rfl,there⟩ := root x hx (mild x hx ⟨kind,lat⟩)
    exact (frail seed home cap there pos wq (no _ at')).1
  refine ⟨one y (close.trans (by omega)) (.inl rfl) (((installed g).present _ _).mp on),fun germ => ?_,fun x side live => ?_⟩
  · obtain ⟨c,k,home,rfl,there⟩ := root y (close.trans (by omega)) germ
    obtain ⟨_,h1,h2⟩ := frail seed home cap there pos wq (no _ (.inl rfl))
    have young := beforeCompute g e (seed g e.j) (room1024 e) _ (home k) s (le_self_add.trans cap) germ
    have ready := (Gap15.affordable (s:=e.j.s) (huge g)).fit
    have ages := stages e.j.s
    refine ⟨?_,h1,h2,addr germ⟩
    change (e.j.data (body e.j c k.val) s).core.val.age.val < _
    omega
  · refine one x ?_ (.inr side) live.1
    rw [abs_le] at close ⊢
    cases r <;> simp [Ten.nearSide] at side <;> omega

/-- Off the grid of a grown home no cell stands with the next address: its home would have stood on the same ground. -/
theorem offgrid (seed : Seeded) (cap : s + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (pos : 1 ≤ w) {y : ℤ}
    (ok : L.sound s) (st : stands L.round L.c k s) (old : 10000*w ≤ L.age s) (arm : onArm D k)
    (strip : Seventeen.strip (pitch e (body e.j L.c k.val) (!D)) e.j.s.B D y) (mid : |body e.j L.c k.val - e.x| ≤ 65*big (installed g).plan e.j.n)
    (no : ¬Strong e y s w) (germ : (e.j.data y s).kind = .germ) :
    (e.j.data (body e.j L.c k.val) s).sprout.addr.val ≠ (e.j.data y s).sprout.addr.val + sign (!D) := by
  intro next
  have B := unitB e
  have capS := le_self_add.trans cap
  have back : body e.j L.c k.val + sign D*e.j.s.B = pitch e (body e.j L.c k.val) (!D) := by
    cases D <;> simp [pitch,Ten.shift,sign]; ring
  have close : |y-(body e.j L.c k.val + sign D*e.j.s.B)| < e.j.s.B ∧ y ≠ body e.j L.c k.val + sign D*e.j.s.B := by
    rw [back,abs_lt]
    unfold Seventeen.strip at strip
    cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at strip <;> omega
  have far : |y - e.x| ≤ 66*big (installed g).plan e.j.n := by
    have := close.1
    rw [abs_lt] at this
    rw [abs_le] at mid ⊢
    cases D <;> simp [sign] at this <;> omega
  obtain ⟨c,l,home,rfl,on⟩ := ownRoot far germ
  have l1 : (e.j.data (body e.j L.c k.val) s).sprout.addr.val = k.val := st.2.1
  have l2 : (e.j.data (body e.j c l.val) s).sprout.addr.val = l.val := on.2
  rw [l1,l2] at next
  have out : l.val = k.val + sign D := by cases D <;> simp [sign] at next ⊢ <;> omega
  have shift : c - L.c = body e.j c l.val - (body e.j L.c k.val + sign D*e.j.s.B) := by unfold body; rw [out]; ring
  rcases Nat.lt_or_ge (face e c l s).age 60000000 with young|aged
  · have zero := youngZero seed home capS on young
    unfold dist at zero
    unfold onArm at arm
    cases D <;> simp [sign] at out arm <;> omega
  obtain ⟨M,a,v,rfl,tr⟩ := census seed home cap on aged
  have most : sizeRank (M.tag a).width ≤ sizeRank w := by
    by_contra! more
    exact no ⟨M,l,a,v,rfl,on,tr,.inl more⟩
  have small : (M.tag a).width < 4*w := by
    by_contra! large
    exact absurd (rank_four pos large) (not_lt.mpr most)
  have H := high_one e
  have loS := L.after seed capS ok st
  have core := (L.core seed loS capS ok).mark
  have lng := L.long seed loS capS core (by omega)
  have lo : (↑(L.b+1):Time) ≤ a := by
    have soon := tr.soon
    have w1 : ((7500*(M.tag a).width:ℕ):Time) ≤ ((30000*w:ℕ):Time) := by exact_mod_cast (by omega)
    have w2 : ((650000*w:ℕ):Time) ≤ ((65*L.age s:ℕ):Time) := by exact_mod_cast (by omega)
    have w3 := mul_le_mul_of_nonneg_right w1 (zero_le (a:=e.j.s.high))
    have w4 := mul_le_mul_of_nonneg_right w2 (zero_le (a:=e.j.s.high))
    have w5 : (1:Time) ≤ w := by exact_mod_cast pos
    push_cast at *
    rify at *
    nlinarith
  have both := (L.core seed lo (tr.before.trans capS) (ok.earlier tr.before)).mark
  have other := (M.core seed tr.lo (tr.before.trans capS) tr.sound).mark
  have p1 : e.j.present L.c a := ((installed g).present _ _).mpr (by
    have : body e.j L.c L.m.val = L.c := by unfold body; rw [L.born.mid]; ring
    rw [←this]; exact both.1.trans_ne (by decide : Kind.germ ≠ .vac))
  have p2 : e.j.present M.c a := ((installed g).present _ _).mpr (by
    have : body e.j M.c M.m.val = M.c := by unfold body; rw [M.born.mid]; ring
    rw [←this]; exact other.1.trans_ne (by decide : Kind.germ ≠ .vac))
  have k₀ := e.j.ground.regular.legal a _ _ p1 p2
  have k₁ := e.j.ground.regular.legal a _ _ p2 p1
  change _ → _ + (e.j.s.B:ℤ) ≤ _ at k₀ k₁
  rw [←shift] at close
  obtain ⟨n1,n2⟩ := close
  rw [abs_lt] at n1
  have : M.c ≠ L.c := fun h => n2 (by rw [←sub_eq_zero,←shift,h,sub_self])
  omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.loosen
