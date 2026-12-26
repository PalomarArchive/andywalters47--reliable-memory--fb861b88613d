module

public import Race.Box1

/-! §21.11. How often a foe close to a boundary of its stage can stand near an arm: a number of steps which is a fixed
multiple of the size, by counting disjoint boxes. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r D : Bool} {a b s t u T : Time} {L : Life e} {S v w : ℕ}

/-- The stage before a stage: it ends where this one starts, and it ends with the size which this one keeps. -/
theorem Stamp.older {R A v : ℕ} {f : ℕ → ℕ} (big : 10^30 ≤ R) (ph : ∀ d ≤ A, ∃ v, Phase R d (Stamp.series R f d) v)
    (p : Phase R A (Stamp.series R f A) v) (start : 0 < (Stamp.series R f A).start) :
    ∃ u, Phase R ((Stamp.series R f A).start-1) (Stamp.series R f ((Stamp.series R f A).start-1)) u ∧
      (Stamp.series R f ((Stamp.series R f A).start-1)).width = v ∧ v ≤ 2*u+1 ∧
      (Stamp.series R f ((Stamp.series R f A).start-1)).start + R*u = (Stamp.series R f A).start ∧
      (Stamp.series R f ((Stamp.series R f A).start-1)).limit = (Stamp.series R f A).start := by
  obtain ⟨x,y,z,s,l⟩ := Stamp.turned (R:=R) (f:=f) A start
  generalize hz : Stamp.series R f A = Z at *
  obtain ⟨u,q⟩ := ph (Z.start-1) (by omega)
  obtain ⟨u',q'⟩ := ph Z.start y
  have span := p.span
  have s1 := q'.span
  rw [s,l] at s1
  have s2 := q.span
  have u0 := q.pos
  have u1 : 10^30*u ≤ R*u := Nat.mul_le_mul_right u big
  have g2 : (Stamp.series R f (Z.start-1)).gate = (Stamp.series R f (Z.start-1)).start + R*u/10 := by
    unfold Stamp.gate; rw [s2,Nat.add_sub_cancel_left]
  have l1 := l
  rw [z,Stamp.later,ite_eq_right (by rw [g2]; omega),Stamp.roll,ite_eq_left (by rw [x]; omega)] at l1
  change Z.start-1+1 + R*_ = _ at l1
  have width : (Stamp.series R f (Z.start-1)).width = v := Nat.eq_of_mul_eq_mul_left (by omega : 0 < R) (by omega)
  have := q.hi
  exact ⟨u,q,width,by omega,by omega,x⟩

/-- Two dates of one home, both close to a boundary and not far apart, are close to the same boundary. -/
theorem Life.apart (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ a) (ab : a ≤ b) (cap : b ≤ e.stop) (ok : L.sound b) (pos : 1 ≤ w)
    (w1 : w ≤ 800*(L.tag a).width) (w2 : (L.tag a).width ≤ 4*w) (w3 : w ≤ 800*(L.tag b).width) (w4 : (L.tag b).width ≤ 4*w)
    (ea : L.edge a) (eb : L.edge b) (soon : L.age b ≤ L.age a + e.j.s.plan.R*w/1000000) : L.age b ≤ L.age a + 6000000*w := by
  have big : 10^30 ≤ e.j.s.plan.R := vast' g
  obtain ⟨_,_,f,v,book,tag,p,ph⟩ := L.view seed (lo.trans ab) cap ok
  have st := L.core seed lo (ab.trans cap) (ok.earlier ab)
  have tagA : L.tag a = Stamp.series e.j.s.plan.R f (L.age a) := book a ab L.m st
  have mono := Run.agesTo seed L lo ab cap ok
  obtain ⟨u,q⟩ := ph _ mono
  rw [←tag] at p
  rw [←tagA] at q
  have gate (t : Time) (v : ℕ) (p : Phase e.j.s.plan.R (L.age t) (L.tag t) v) : (L.tag t).gate = (L.tag t).start + e.j.s.plan.R*v/10 := by
    unfold Stamp.gate; rw [p.span,Nat.add_sub_cancel_left]
  have gb := gate b v p
  have ga := gate a u q
  have big0 : 10^30*w ≤ e.j.s.plan.R*w := Nat.mul_le_mul_right w big
  have sc (x W : ℕ) (h1 : W ≤ 2*x+1) (h2 : 1 ≤ x) (h3 : w ≤ 800*W) : e.j.s.plan.R*w ≤ 2400*(e.j.s.plan.R*x) := by
    calc _ ≤ e.j.s.plan.R*(2400*x) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have r1 := sc v _ p.hi p.pos w3
  have r2 := sc u _ q.hi q.pos w1
  have s1 := p.span
  have s2 := q.span
  have a1 := p.after
  have a2 := p.before
  have a3 := q.after
  have a4 := q.before
  unfold Life.edge at ea eb
  rw [ga] at ea
  rw [gb] at eb
  rcases Nat.lt_or_ge (L.tag b).start (L.age a) with inn|out
  · obtain ⟨x,y⟩ := Stamp.back (R:=e.j.s.plan.R) (f:=f) mono (by rw [←tag]; exact inn)
    rw [←tagA,←tag] at x y
    have same : u = v := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e.j.s.plan.R) (by omega)
    subst same
    omega
  · by_cases zero : (L.tag b).start = 0
    · omega
    obtain ⟨x,y,_,_,_⟩ := Stamp.turned (R:=e.j.s.plan.R) (f:=f) (L.age b) (by rw [←tag]; omega)
    rw [←tag] at x y
    rcases Nat.eq_or_lt_of_le out with same|less
    · omega
    -- a lies in the stage before
    have back : (L.tag a).limit = (L.tag b).start := by
      obtain ⟨u0,q0,_,u1,u2,u3⟩ := Stamp.older big ph (by rw [←tag]; exact p) (by rw [←tag]; omega)
      rw [←tag] at q0 u2 u3
      have : e.j.s.plan.R*v ≤ 3*(e.j.s.plan.R*u0) := by
        calc _ ≤ e.j.s.plan.R*(3*u0) := Nat.mul_le_mul_left _ (by have := q0.pos; omega)
          _ = _ := by ring
      obtain ⟨_,h⟩ := Stamp.back (R:=e.j.s.plan.R) (f:=f) (d:=L.age a) (a:=(L.tag b).start-1) (by omega) (by omega)
      rw [←tagA] at h
      omega
    omega

/-- At the date s a foe close to a boundary of its stage, of about the size w, stands at most X*w places from c. -/
def Turny (e : Round g) (c : ℤ) (X w : ℕ) (s : Time) : Prop :=
  ∃ (M : Life e) (k : Address e.j.s) (a : Time) (v : ℕ), Traced M k s a v ∧ M.edge a ∧ w ≤ 800*(M.tag a).width ∧
    (M.tag a).width ≤ 4*w ∧ |M.c - c| ≤ ((X*w:ℕ):ℤ)*e.j.s.B

/-- What a date with such a foe leaves behind: a block of cells of the home during a long time. -/
structure Mark (e : Round g) (c : ℤ) (X w : ℕ) (s : Time) (M : Life e) (a : Time) (N : ℕ) (x y : Address e.j.s) : Prop where
  before : a ≤ s
  soon : s ≤ a + (30000*w:ℕ)*e.j.s.high
  sound : M.sound a
  edge : M.edge a
  large : w ≤ 800*(M.tag a).width
  small : (M.tag a).width ≤ 4*w
  near : |M.c - c| ≤ ((X*w:ℕ):ℤ)*e.j.s.B
  bN : M.b+1 ≤ N
  long : (N:Time) + (e.j.s.plan.R*w/100000000:ℕ)*e.j.s.high ≤ a
  xc : x.val ≤ center e.j.s
  yc : center e.j.s ≤ y.val
  size : (w:ℤ) ≤ 2400*(y.val - x.val + 1)
  arms : center e.j.s - 4*w ≤ x.val ∧ y.val ≤ center e.j.s + 4*w
  all : ∀ i : Address e.j.s, x.val ≤ i.val → i.val ≤ y.val → ∀ s : Time, (N:Time) ≤ s → s ≤ a → stands M.round M.c i s

theorem Turny.mark (seed : Seeded) {X : ℕ} (h : Turny e c X w s) (cap : s ≤ e.stop) (_pos : 1 ≤ w) :
    ∃ M a N x y, Mark e c X w s M a N x y := by
  obtain ⟨M,k,a,v,tr,edge,w1,w2,near'⟩ := h
  have capA := tr.before.trans cap
  obtain ⟨N,x,y,bN,long,_,xc,yc,size,all⟩ := M.box seed tr.lo capA tr.sound tr.phase tr.aged edge
  have Na : (N:Time) ≤ a := le_self_add.trans long
  have sx := (M.ages seed tr.lo capA tr.sound (all x le_rfl (xc.trans yc) a Na le_rfl)).2.2
  have sy := (M.ages seed tr.lo capA tr.sound (all y (xc.trans yc) le_rfl a Na le_rfl)).2.2
  refine ⟨M,a,N,x,y,tr.before,tr.soon.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) zero_le) _),
    tr.sound,edge,w1,w2,near',bN,(add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le) _).trans long,xc,yc,by omega,?_,all⟩
  · have : e.j.s.plan.R*w ≤ 800*(e.j.s.plan.R*(M.tag a).width) := by
      calc _ ≤ e.j.s.plan.R*(800*(M.tag a).width) := Nat.mul_le_mul_left _ w1
        _ = _ := by ring
    omega
  · unfold dist at sx sy; omega

/-- Two marks whose boxes meet belong to dates which are close. -/
theorem Mark.meet (seed : Seeded) {X n₁ n₂ N₁ N₂ : ℕ} {s₁ s₂ a₁ a₂ p : Time} {M₁ M₂ : Life e} {x₁ x₂ y₁ y₂ i₁ i₂ : Address e.j.s} (pos : 1 ≤ w)
    (h₁ : Mark e c X w s₁ M₁ a₁ N₁ x₁ y₁) (h₂ : Mark e c X w s₂ M₂ a₂ N₂ x₂ y₂) (cap : s₂ ≤ e.stop)
    (d₁ : s₁ ≤ p + (n₁+1:ℕ)*((2+stride:ℕ)*e.j.s.high)) (d₂ : p + (n₂:Time)*((2+stride:ℕ)*e.j.s.high) ≤ s₂) (far : n₁ + 1000000*w ≤ n₂)
    (t1 : (N₁:Time) ≤ t) (t2 : t ≤ a₁) (t3 : (N₂:Time) ≤ t)
    (t4 : a₂ ≤ t + (e.j.s.plan.R*w/100000000:ℕ)*e.j.s.high + 1) (i1 : x₁.val ≤ i₁.val) (i2 : i₁.val ≤ y₁.val) (i3 : x₂.val ≤ i₂.val)
    (i4 : i₂.val ≤ y₂.val) (same : |body e.j M₁.c i₁.val - body e.j M₂.c i₂.val| < e.j.s.B) : False := by
  have H := high_one e
  have H0 := zero_lt_one.trans_le H
  have big : 10^30*w ≤ e.j.s.plan.R*w := Nat.mul_le_mul_right w (vast' g)
  have str : 2+stride = 1429 := by unfold stride; rw [show p₁ = 132 by rfl]
  rw [str] at d₁ d₂
  have cancel (A B : ℕ) (h : p + (A:Time)*e.j.s.high ≤ p + (B:Time)*e.j.s.high) : A ≤ B := by
    have := le_of_mul_le_mul_right (le_of_add_le_add_left h) H0
    exact_mod_cast this
  have e₁ : s₁ ≤ p + ((n₁+1)*1429:ℕ)*e.j.s.high := d₁.trans_eq (by push_cast; ring)
  have e₂ : p + (n₂*1429:ℕ)*e.j.s.high ≤ s₂ := (le_of_eq (by push_cast; ring)).trans d₂
  have join (A B : ℕ) : p + (A:Time)*e.j.s.high + (B:Time)*e.j.s.high = p + ((A+B:ℕ):Time)*e.j.s.high := by push_cast; ring
  have ab : a₁ ≤ a₂ := by
    by_contra! no
    have := cancel _ _ ((e₂.trans (h₂.soon.trans (add_le_add_left (no.le.trans (h₁.before.trans e₁)) _))).trans_eq (join _ _))
    omega
  have cap₂ := h₂.before.trans cap
  have g₁ := (h₁.all i₁ i1 i2 t t1 t2)
  have g₂ := (h₂.all i₂ i3 i4 t t3 (t2.trans ab))
  have p1 : e.j.present (body e.j M₁.c i₁.val) t := ((installed g).present _ _).mpr (Eq.trans_ne g₁.1 (by decide : Kind.germ ≠ .vac))
  have p2 : e.j.present (body e.j M₂.c i₂.val) t := ((installed g).present _ _).mpr (Eq.trans_ne g₂.1 (by decide : Kind.germ ≠ .vac))
  have k₀ := e.j.ground.regular.legal t _ _ p1 p2
  have k₁ := e.j.ground.regular.legal t _ _ p2 p1
  change _ → _ + (e.j.s.B:ℤ) ≤ _ at k₀ k₁
  have eq : body e.j M₁.c i₁.val = body e.j M₂.c i₂.val := by rw [abs_lt] at same; omega
  have addr : i₁.val = i₂.val := by
    have a := g₁.2.1
    have b := g₂.2.1
    change (e.j.data (body e.j M₁.c i₁.val) t).core.val.addr.val = _ at a
    change (e.j.data (body e.j M₂.c i₂.val) t).core.val.addr.val = _ at b
    rw [eq] at a
    exact a.symm.trans b
  have hc : M₁.c = M₂.c := by unfold body at eq; rw [addr] at eq; linarith
  have hm : M₁.m = M₂.m := Subtype.ext (M₁.born.mid.trans M₂.born.mid.symm)
  have hage (t : Time) : M₁.age t = M₂.age t := by unfold Life.age; rw [hc,hm]
  have htag (t : Time) : M₁.tag t = M₂.tag t := by unfold Life.tag; rw [hc,hm]
  have edge₁ : M₂.edge a₁ := by have := h₁.edge; unfold Life.edge at this ⊢; rwa [←hage,←htag]
  have lo : (↑(M₂.b+1):Time) ≤ a₁ := (Nat.cast_le.mpr h₂.bN).trans (t3.trans t2)
  have w1 := h₁.large
  have w2 := h₁.small
  rw [htag] at w1 w2
  have close := spanMarch (e:=M₂.round) seed cap₂ h₂.sound (M₂.core seed lo (ab.trans cap₂) (h₂.sound.earlier ab)) ab (e.j.s.plan.R*w/1000000) (by
    refine t4.trans ?_
    rw [add_assoc]
    refine add_le_add t2 ?_
    refine (add_le_add_right H _).trans ?_
    calc _ = ((e.j.s.plan.R*w/100000000+1:ℕ):Time)*e.j.s.high := by push_cast; ring
      _ ≤ ((e.j.s.plan.R*w/1000000*25:ℕ):Time)*e.j.s.high := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
      _ = _ := by push_cast; rw [mul_assoc]; rfl)
  have near' := M₂.apart seed lo ab cap₂ h₂.sound pos w1 w2 h₂.large h₂.small edge₁ h₂.edge close
  have slow := M₂.slow seed lo ab cap₂ h₂.sound
  have w4 := h₂.small
  have slow' : a₂ ≤ a₁ + ((132*(6000000*w+8*w+4):ℕ):Time)*e.j.s.high :=
    slow.trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) _)
  have := cancel _ _ ((e₂.trans (h₂.soon.trans (add_le_add_left (slow'.trans (add_le_add_left (h₁.before.trans e₁) _)) _))).trans_eq
    (by rw [join,join]))
  omega

/-- The number of steps with such a foe in one class of steps which are far apart. -/
theorem sparse (seed : Seeded) {X T n : ℕ} {p : Time} (I : Finset ℕ) (pos : 1 ≤ w) (cap : p + (n:Time)*((2+stride:ℕ)*e.j.s.high) ≤ e.stop)
    (len : n*(2+stride) ≤ T*(e.j.s.plan.R*w)) (all : ∀ j ∈ I, j < n ∧ ∃ s, p + (j:Time)*((2+stride:ℕ)*e.j.s.high) ≤ s ∧
      s ≤ p + (j+1:ℕ)*((2+stride:ℕ)*e.j.s.high) ∧ Turny e c X w s)
    (far : ∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ < j₂ → j₁ + 1000000*w ≤ j₂) : I.card ≤ (4800*(X+4)+2)*(T*200000000+4) := by
  have B := unitB e
  have big : 10^30*w ≤ e.j.s.plan.R*w := Nat.mul_le_mul_right w (vast' g)
  have H := high_one e
  obtain ⟨h,hh⟩ : ∃ h : ℕ, e.j.s.high = (h:Time) := ⟨_,Run.high_eq e⟩
  have h0 : 1 ≤ h := by rw [hh] at H; exact_mod_cast H
  have step (j : ℕ) (hj : j ∈ I) : ∃ s M a N x y, Mark e c X w s M a N x y ∧ p + (j:Time)*((2+stride:ℕ)*e.j.s.high) ≤ s ∧
      s ≤ p + (j+1:ℕ)*((2+stride:ℕ)*e.j.s.high) ∧ s ≤ p + (n:Time)*((2+stride:ℕ)*e.j.s.high) := by
    obtain ⟨jn,s,s1,s2,t⟩ := all j hj
    have s3 : s ≤ p + (n:Time)*((2+stride:ℕ)*e.j.s.high) :=
      s2.trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr jn) zero_le) _)
    obtain ⟨M,a,N,x,y,m⟩ := t.mark seed (s3.trans cap) pos
    exact ⟨s,M,a,N,x,y,m,s1,s2,s3⟩
  rcases I.eq_empty_or_nonempty with rfl|⟨j₀,hj₀⟩
  · exact Nat.zero_le _
  obtain ⟨_,M₀,_,_,x₀,_⟩ := step j₀ hj₀
  have : Nonempty (Life e) := ⟨M₀⟩
  have : Nonempty (Address e.j.s) := ⟨x₀⟩
  choose! s M a N x y mark s1 s2 s3 using step
  generalize hq : e.j.s.plan.R*w/100000000 = q at *
  have q0 : 1 ≤ q := by omega
  let b : ℕ → Gacs.Paper.Race.Boxes.Box := fun j => ⟨body e.j (M j).c (x j).val,(((y j).val-(x j).val+1)*e.j.s.B).toNat,⌊a j⌋₊-q*h,q*h⟩
  have m0 : 1 ≤ (w+2399)/2400 := by omega
  have wideOf (j : ℕ) (hj : j ∈ I) : ((b j).wide:ℤ) = ((y j).val-(x j).val+1)*e.j.s.B := by
    have m := mark j hj
    have := m.xc; have := m.yc
    exact Int.toNat_of_nonneg (mul_nonneg (by omega) B.1.le)
  have back (j : ℕ) (hj : j ∈ I) : N j + q*h ≤ ⌊a j⌋₊ := by
    have := (mark j hj).long
    rw [hh,hq] at this
    exact Nat.le_floor (by push_cast; exact this)
  refine (Gacs.Paper.Race.Boxes.few_boxes I b (m:=(w+2399)/2400*e.j.s.B) (h:=q*h) (X:=4800*(X+4)+1) (T:=T*200000000+3)
    (Nat.mul_pos m0 (by exact_mod_cast B.1)) (Nat.mul_pos q0 h0) (c-((X+4)*w:ℕ)*e.j.s.B) (⌊p⌋₊-(30000*w*h+q*h+1)) ?_ ?_ ?_).trans
    (le_of_eq (by ring))
  · intro j hj
    refine ⟨?_,le_rfl⟩
    have m := mark j hj
    have := m.size
    rw [←Nat.cast_le (α:=ℤ),wideOf j hj]
    push_cast
    exact mul_le_mul_of_nonneg_right (by omega) B.1.le
  · intro j hj
    have m := mark j hj
    have near' := m.near
    have a1 := m.arms.1
    have a2 := m.arms.2
    rw [abs_le] at near'
    push_cast at near'
    have cell : (b j).cell = (M j).c + ((x j).val - center e.j.s)*e.j.s.B := rfl
    have x1 : (-(4*w):ℤ)*e.j.s.B ≤ ((x j).val - center e.j.s)*e.j.s.B := mul_le_mul_of_nonneg_right (by omega) B.1.le
    have y1 : ((y j).val - center e.j.s)*(e.j.s.B:ℤ) ≤ (4*w:ℤ)*e.j.s.B := mul_le_mul_of_nonneg_right (by omega) B.1.le
    refine ⟨?_,?_,?_,?_⟩
    · rw [cell]; push_cast; linarith
    · rw [cell,wideOf j hj]
      have big₁ : (w:ℤ) ≤ 2400*((w+2399)/2400:ℕ) := by omega
      have m1 : (1:ℤ) ≤ ((w+2399)/2400:ℕ) := by exact_mod_cast m0
      have big₂ : ((X+4)*w:ℤ)*e.j.s.B ≤ (X+4)*(2400*((w+2399)/2400:ℕ))*e.j.s.B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big₁ (by positivity)) B.1.le
      have big₃ : (1:ℤ)*e.j.s.B ≤ ((w+2399)/2400:ℕ)*e.j.s.B := mul_le_mul_of_nonneg_right m1 B.1.le
      push_cast at big₂ big₃ ⊢
      linarith
    · have : ⌊p⌋₊ ≤ ⌊a j⌋₊ + 30000*w*h := by
        have u := ((le_self_add.trans (s1 j hj)).trans m.soon)
        rw [hh] at u
        have v := Nat.floor_mono u
        rw [show a j + ((30000*w:ℕ):Time)*(h:Time) = a j + ((30000*w*h:ℕ):Time) by push_cast; ring,Nat.floor_add_natCast zero_le] at v
        exact v
      change _ ≤ ⌊a j⌋₊-q*h
      omega
    · have low := back j hj
      change ⌊a j⌋₊-q*h+q*h ≤ _
      have : ⌊a j⌋₊ ≤ ⌊p⌋₊ + n*(2+stride)*h := by
        have u := m.before.trans (s3 j hj)
        rw [hh] at u
        have v := Nat.floor_mono u
        rw [show p + (n:Time)*((2+stride:ℕ)*(h:Time)) = p + ((n*(2+stride)*h:ℕ):Time) by push_cast; ring,Nat.floor_add_natCast zero_le] at v
        exact v
      have more : n*(2+stride) + (30000*w + q + 1) ≤ (T*200000000+3)*q := by
        have : T*(e.j.s.plan.R*w) ≤ T*(200000000*q) := Nat.mul_le_mul_left _ (by omega)
        have : (T*200000000+3)*q = T*(200000000*q) + 3*q := by ring
        omega
      have more' := Nat.mul_le_mul_right h more
      have : (n*(2+stride) + (30000*w + q + 1))*h = n*(2+stride)*h + 30000*w*h + q*h + h := by ring
      have : (T*200000000+3)*q*h = (T*200000000+3)*(q*h) := by ring
      omega
  · have one (j₁ : ℕ) (h₁ : j₁ ∈ I) (j₂ : ℕ) (h₂ : j₂ ∈ I) (less : j₁ < j₂) (z : ℤ) (t : ℕ) (k₁ : (b j₁).has z t) (k₂ : (b j₂).has z t) : False := by
      have cellAt (j : ℕ) (hj : j ∈ I) (k : (b j).has z t) : ∃ i : Address e.j.s, (x j).val ≤ i.val ∧ i.val ≤ (y j).val ∧
          body e.j (M j).c i.val ≤ z ∧ z < body e.j (M j).c i.val + e.j.s.B := by
        obtain ⟨l1,l2,_,_⟩ := k
        rw [wideOf j hj] at l2
        change body e.j (M j).c (x j).val ≤ z at l1
        change z < body e.j (M j).c (x j).val + _ at l2
        have d0 : 0 ≤ (z - body e.j (M j).c (x j).val)/(e.j.s.B:ℤ) := Int.ediv_nonneg (by omega) B.1.le
        have d1 : (z - body e.j (M j).c (x j).val)/(e.j.s.B:ℤ) < (y j).val-(x j).val+1 := Int.ediv_lt_of_lt_mul B.1 (by linarith)
        have d2 := Int.mul_ediv_add_emod (z - body e.j (M j).c (x j).val) (e.j.s.B:ℤ)
        have d3 := Int.emod_nonneg (z - body e.j (M j).c (x j).val) B.1.ne'
        have d4 := Int.emod_lt_of_pos (z - body e.j (M j).c (x j).val) B.1
        generalize (z - body e.j (M j).c (x j).val)/(e.j.s.B:ℤ) = d at *
        have px := (x j).property
        have py := (y j).property
        rw [Set.mem_Ico] at px py
        have at' : body e.j (M j).c ((x j).val+d) = body e.j (M j).c (x j).val + e.j.s.B*d := by unfold body; ring
        refine ⟨⟨(x j).val+d,Set.mem_Ico.mpr ⟨by omega,by omega⟩⟩,by change _ ≤ (x j).val+d; omega,by change (x j).val+d ≤ _; omega,?_,?_⟩
        · change body e.j (M j).c ((x j).val+d) ≤ z; rw [at']; linarith
        · change z < body e.j (M j).c ((x j).val+d) + _; rw [at']; linarith
      obtain ⟨i₁,p1,p2,p3,p4⟩ := cellAt j₁ h₁ k₁
      obtain ⟨i₂,p5,p6,p7,p8⟩ := cellAt j₂ h₂ k₂
      obtain ⟨_,_,t1,t2⟩ := k₁
      obtain ⟨_,_,t3,t4⟩ := k₂
      change ⌊a j₁⌋₊-q*h ≤ t at t1
      change t < ⌊a j₁⌋₊-q*h+q*h at t2
      change ⌊a j₂⌋₊-q*h ≤ t at t3
      have b1 := back j₁ h₁
      have b2 := back j₂ h₂
      refine Mark.meet seed pos (mark j₁ h₁) (mark j₂ h₂) ((s3 j₂ h₂).trans cap) (s2 j₁ h₁) (s1 j₂ h₂) (far j₁ h₁ j₂ h₂ less) (t:=(t:Time))
        (Nat.cast_le.mpr (by omega)) ((Nat.cast_le.mpr (by omega)).trans (Nat.floor_le zero_le)) (Nat.cast_le.mpr (by omega)) ?_ p1 p2 p5 p6 (by rw [abs_lt]; omega)
      rw [hq,hh]
      refine (Nat.lt_floor_add_one (a j₂)).le.trans ?_
      have : ⌊a j₂⌋₊ ≤ t + q*h := by omega
      have : ((⌊a j₂⌋₊:ℕ):Time) ≤ ((t+q*h:ℕ):Time) := Nat.cast_le.mpr this
      push_cast at this
      exact add_le_add_left this 1
    intro j₁ h₁ j₂ h₂ ne z t k₁ k₂
    rcases lt_or_gt_of_ne ne with l|l
    · exact one j₁ h₁ j₂ h₂ l z t k₁ k₂
    · exact one j₂ h₂ j₁ h₁ l z t k₂ k₁

/-- §21.11. The number of steps with such a foe is at most a fixed multiple of the size. -/
theorem fewTurns (seed : Seeded) {X T n : ℕ} {p : Time} (I : Finset ℕ) (pos : 1 ≤ w) (cap : p + (n:Time)*((2+stride:ℕ)*e.j.s.high) ≤ e.stop)
    (len : n*(2+stride) ≤ T*(e.j.s.plan.R*w)) (all : ∀ j ∈ I, j < n ∧ ∃ s, p + (j:Time)*((2+stride:ℕ)*e.j.s.high) ≤ s ∧
      s ≤ p + (j+1:ℕ)*((2+stride:ℕ)*e.j.s.high) ∧ Turny e c X w s) :
    I.card ≤ 1000000*w*((4800*(X+4)+2)*(T*200000000+4)) := by
  have K0 : 0 < 1000000*w := by omega
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun j => j % (1000000*w)) (t:=Finset.range (1000000*w))
    (fun j _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ K0)))]
  refine (Finset.sum_le_card_nsmul _ _ ((4800*(X+4)+2)*(T*200000000+4)) fun ρ _ => ?_).trans_eq (by rw [Finset.card_range,smul_eq_mul])
  refine sparse seed _ pos cap len (fun j hj => all j (Finset.mem_filter.mp hj).1) fun j₁ h₁ j₂ h₂ less => ?_
  have e₁ := (Finset.mem_filter.mp h₁).2
  have e₂ := (Finset.mem_filter.mp h₂).2
  have : 1000000*w ∣ j₂ - j₁ := (Nat.modEq_iff_dvd' less.le).mp (e₁.trans e₂.symm)
  have := Nat.le_of_dvd (by omega) this
  omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Mark.meet
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.fewTurns
