module

public import Race.Event

/-! §21.11. A home whose tosses are 1 rises: some stages later it has more digits, or it is full, or another home near by
has more digits or shows a 1. Stated for a span of time in which nothing of this happens: such a span is short. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m x y : Address e.j.s} {r D : Bool} {a b q s t u T t₀ t₁ : Time} {L : Life e} {S v w d X ρ : ℕ}

/-- Up to its end a stage keeps its limits. -/
theorem Stamp.holds {R a d : ℕ} {f : ℕ → ℕ} (after : a ≤ d) (before : d < (Stamp.series R f a).limit) :
    (Stamp.series R f d).start = (Stamp.series R f a).start ∧ (Stamp.series R f d).limit = (Stamp.series R f a).limit := by
  induction d,after using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n paid ih =>
    obtain ⟨x,y⟩ := ih ((Nat.lt_succ_self _).trans before)
    rw [Stamp.series,Stamp.later]
    split
    · rw [Stamp.roll,ite_eq_right (by change n+1 ≠ (Stamp.series R f n).limit; omega)]
      exact ⟨x,y⟩
    · rw [Stamp.roll,ite_eq_right (by omega)]
      exact ⟨x,y⟩

/-- A span of time in which no home near by has more than ρ digits or shows a 1 at ρ digits. -/
structure Still (L : Life e) (ρ : ℕ) (t₀ t₁ : Time) : Prop where
  lo : (↑(L.b+1):Time) ≤ t₀
  span : t₀ ≤ t₁
  cap : t₁ + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop
  mid : |L.c - e.x| ≤ 62*big (installed g).plan e.j.n
  dyed : ∀ i : Address e.j.s, Dyed e (body e.j L.c i.val) t₁
  loud : ∀ s ∈ Set.Icc t₀ t₁, ¬Loud e L.c 91 ρ s
  tall : ∀ s ∈ Set.Icc t₀ t₁, ¬Taller e L.c ρ s

/-- In such a span a home with ρ digits is not cut. -/
theorem Still.whole (F : Still L ρ t₀ t₁) (seed : Seeded) (ok : L.sound t₀) (rank : sizeRank (L.tag t₀).width = ρ) : L.sound t₁ := by
  by_contra no
  have H := high_one e
  have capT : t₁ ≤ e.stop := le_self_add.trans F.cap
  obtain ⟨_,n,_,_,le,whole,gone,_⟩ := L.struck seed capT no
  have big : 10^30*4^ρ ≤ e.j.s.plan.R*4^ρ := Nat.mul_le_mul_right _ (vast' g)
  have t₀n : t₀ < (↑(n+1):Time) := by
    by_contra! h
    exact gone (ok.earlier h)
  -- the run just before
  have m1 : max t₀ n < (↑(n+1):Time) := max_lt t₀n (by exact_mod_cast Nat.lt_succ_self n)
  have okM := whole _ m1
  have capM : max t₀ n ≤ e.stop := (m1.le.trans le).trans capT
  have loM : (↑(L.b+1):Time) ≤ max t₀ n := F.lo.trans (le_max_left _ _)
  obtain ⟨j,jL,j1,j2,size,bit⟩ := L.runAt seed loM capM okM
  have rank' : sizeRank j.size = ρ := by
    refine le_antisymm (not_lt.mp fun h => F.tall _ ⟨le_max_left _ _,m1.le.trans le⟩ ⟨j,_,j1,j2.le,le_rfl,le_self_add,h,?_⟩) ?_
    · rw [jL,sub_self,abs_zero]; exact mul_nonneg (Int.natCast_nonneg _) (unitB e).1.le
    · rw [size,←rank]
      refine sizeRank_mono ?_
      obtain ⟨_,_,f,_,book,_⟩ := L.view seed loM capM okM
      have := centerMonotone (e:=L.round) seed capM okM book L.born.mid (L.core seed F.lo (F.span.trans capT) ok) (le_max_left _ _)
      exact ((stampWidth _).trans_le this).trans_eq (stampWidth _).symm
  have nstop : n < j.stop := by
    have : (n:Time) < j.stop := (le_max_right _ _).trans_lt j2
    exact_mod_cast this
  have jn : (j.n:Time) ≤ (↑(n+1):Time) := j1.trans m1.le
  obtain ⟨l,n',le',jn',l1,l2,near',more,_,gone',other⟩ := j.cutAt seed jn (by exact_mod_cast nstop) ((add_le_add_left le _).trans F.cap)
    (by rw [jL]; have := F.mid; have := (unitB e); omega) (by rw [jL]; exact gone)
  have inT : (↑(n'+1):Time) ∈ Set.Icc t₀ t₁ := by
    refine ⟨?_,le'.trans le⟩
    by_contra! h
    exact gone' (by rw [jL]; exact ok.earlier h.le)
  have w1 : j.size < 4^ρ := sizeRank_le.mp rank'.le
  have B0 := (unitB e).1
  rw [jL] at near'
  rcases more with h|⟨h1,h2,h3⟩
  · refine F.tall _ inT ⟨l,_,l1,?_,le_rfl,le_self_add,rank'.symm.trans_lt h,?_⟩
    · exact le_of_mul_le_mul_left (le_self_add.trans l2) two_pos
    · rw [abs_sub_comm]
      refine near'.trans (mul_le_mul_of_nonneg_right ?_ B0.le)
      have := l.size_pos seed
      have a1 := armOf_mono (e:=e) w1.le
      have a2 := armOf_mono (e:=e) (by omega : l.size ≤ 21*l.size)
      exact_mod_cast (by omega : armOf e j.size+armOf e l.size+2 ≤ armOf e (4^ρ)+armOf e (21*l.size)+6)
  · -- the run which cuts shows a 1
    have lsize : l.size < 4^ρ := sizeRank_le.mp (h1.symm.trans rank').le
    have lp : l.part ≠ .wait := by
      intro hp
      unfold Run.bit at h3
      rw [hp] at h3
      exact Bool.noConfusion h3
    have near'' : |l.L.c - L.c| ≤ ((j.size+l.size+2:ℕ):ℤ)*e.j.s.B := by
      rw [abs_sub_comm]
      refine near'.trans (mul_le_mul_of_nonneg_right ?_ B0.le)
      exact_mod_cast Nat.add_le_add_right (Nat.add_le_add (armOf_le _) (armOf_le _)) 2
    refine F.loud _ inT ⟨l.L,l.n,by exact_mod_cast l.lo,l1,?_,l.ok,?_,h1.symm.trans rank',?_,?_,?_,?_⟩
    · have sp := (l.spans seed).2
      have : (↑(n'+1):Time) ≤ l.stop := le_of_mul_le_mul_left (le_self_add.trans l2) two_pos
      refine (this.trans (Nat.cast_le.mpr sp)).trans ?_
      rw [Run.high_eq]
      unfold Run.most
      have : e.j.s.plan.R*l.size ≤ e.j.s.plan.R*4^ρ := Nat.mul_le_mul_left _ lsize.le
      have := Nat.mul_le_mul_right (upper e.j.s.plan.R e.j.n) (by omega : 150*(e.j.s.plan.R*l.size) ≤ 200*(e.j.s.plan.R*4^ρ))
      exact_mod_cast Nat.add_le_add_left this l.n
    · have age := l.age
      obtain ⟨v,p,_⟩ := l.seen seed
      have := p.span
      have := p.pos
      have big' : 400000000*v ≤ e.j.s.plan.R*v := Nat.mul_le_mul_right v (huge g)
      have g1 := p.span_gate
      change (l.tag).start < _
      change _ = l.part.from l.tag at age
      rcases hp : l.part with _|_|_
      · exact (lp hp).elim
      · rw [age,hp]; change _ < l.tag.start+(l.tag.limit-l.tag.start)/40; omega
      · rw [age,hp]; change _ < l.tag.gate-1; omega
    · have : l.bit = (face e l.L.c l.L.m l.n).bit := by
        rcases hp : l.part with _|_|_
        · exact (lp hp).elim
        · unfold Run.bit; rw [hp]
        · unfold Run.bit; rw [hp]
      rw [←this]; exact h3
    · rw [←jL]; exact other
    · refine near''.trans (mul_le_mul_of_nonneg_right ?_ B0.le)
      exact_mod_cast (by omega : j.size+l.size+2 ≤ 91*4^ρ)
    · rw [abs_sub_comm]
      refine near'.trans (mul_le_mul_of_nonneg_right ?_ B0.le)
      have a1 := armOf_mono (e:=e) w1.le
      have a2 := armOf_mono (e:=e) (by omega : l.size ≤ 21*4^ρ)
      exact_mod_cast (by omega : armOf e j.size+armOf e l.size+2 ≤ armOf e (4^ρ)+armOf e (21*4^ρ)+6)

/-- In such a span the home keeps its number of digits. -/
theorem Still.digits (F : Still L ρ t₀ t₁) (seed : Seeded) (ok : L.sound t₀) (rank : sizeRank (L.tag t₀).width = ρ) (h : t ∈ Set.Icc t₀ t₁) :
    sizeRank (L.tag t).width = ρ := by
  have capT : t ≤ e.stop := h.2.trans (le_self_add.trans F.cap)
  have okT := (F.whole seed ok rank).earlier h.2
  have lo := F.lo.trans h.1
  obtain ⟨j,jL,j1,j2,size,_⟩ := L.runAt seed lo capT okT
  refine le_antisymm (not_lt.mp fun h' => F.tall _ h ⟨j,_,j1,j2.le,le_rfl,le_self_add,by rw [size]; exact h',?_⟩) ?_
  · rw [jL,sub_self,abs_zero]; exact mul_nonneg (Int.natCast_nonneg _) (unitB e).1.le
  · rw [←rank]
    refine sizeRank_mono ?_
    obtain ⟨_,_,f,_,book,_⟩ := L.view seed lo capT okT
    have := centerMonotone (e:=L.round) seed capT okT book L.born.mid (L.core seed F.lo (h.1.trans capT) ok) h.1
    exact ((stampWidth _).trans_le this).trans_eq (stampWidth _).symm

/-- After the count all cells of a home show its size and its bit. -/
theorem Life.mature (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ s) (cap : s ≤ e.stop) (ok : L.sound s)
    (p : Phase e.j.s.plan.R (L.age s) (L.tag s) v) (late : 20*(L.tag s).start + 3*(e.j.s.plan.R*(L.tag s).width) ≤ 20*L.age s)
    (st : stands L.round L.c i s) :
    (face e L.c i s).size = (L.tag s).width ∧ (face e L.c i s).bit = (face e L.c L.m s).bit ∧ dist e.j i ≤ (L.tag s).width := by
  obtain ⟨h1,h2,h3⟩ := L.ages seed lo cap ok st
  have big : 10^30*(L.tag s).width ≤ e.j.s.plan.R*(L.tag s).width := Nat.mul_le_mul_right _ (vast' g)
  have vw : e.j.s.plan.R*v ≤ e.j.s.plan.R*(L.tag s).width := Nat.mul_le_mul_left _ p.lo
  have pos := p.pos.trans p.lo
  have gate := p.span_gate
  exact ⟨(L.entered seed lo cap ok st p (by omega)).2.2.2 (by omega),L.bit seed lo cap ok st (by omega),h3⟩

theorem powers : ∀ n, 4 ≤ n → 4*2^n ≤ 3^n := by
  intro n h
  induction n,h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ,pow_succ]; omega

/-- §21.11. Such a span is short. -/
theorem Still.short (F : Still L ρ t₀ t₁) (seed : Seeded) (ok : L.sound t₀) (rank : sizeRank (L.tag t₀).width = ρ)
    (bit : ∀ t ∈ Set.Icc t₀ t₁, L.age t₀ ≤ (L.tag t).start → (L.tag t).start < L.age t → (face e L.c L.m t).bit = true) :
    L.age t₁ < L.age t₀ + 9*(e.j.s.plan.R*4^ρ) := by
  by_contra! long
  have capT : t₁ ≤ e.stop := le_self_add.trans F.cap
  have ok₁ := F.whole seed ok rank
  have lo₁ := F.lo.trans F.span
  obtain ⟨_,_,f,_,book,_,_,ph⟩ := L.view seed lo₁ capT ok₁
  have R0 : 10^30 ≤ e.j.s.plan.R := vast' g
  have R1 : 0 < e.j.s.plan.R := by omega
  have scale (a b : ℕ) (h : a ≤ b) : e.j.s.plan.R*a ≤ e.j.s.plan.R*b := Nat.mul_le_mul_left _ h
  have large (a : ℕ) : 10^30*a ≤ e.j.s.plan.R*a := Nat.mul_le_mul_right a R0
  -- the date of an age
  have dates (a : ℕ) (h1 : L.age t₀ < a) (h2 : a ≤ L.age t₁) : ∃ N : ℕ, (↑(L.b+1):Time) ≤ N ∧ t₀ ≤ N ∧ (N:Time) ≤ t₁ ∧ L.age N = a ∧
      L.tag N = Stamp.series e.j.s.plan.R f a := by
    obtain ⟨N,b1,b2,b3,_⟩ := L.firstDate seed lo₁ capT ok₁ h2
    have b1' : (↑(L.b+1):Time) ≤ N := Nat.cast_le.mpr b1
    refine ⟨N,b1',?_,b2,b3,?_⟩
    · by_contra! no
      have := Run.agesTo seed L b1' no.le (F.span.trans capT) ok
      omega
    · rw [←b3]; exact book N b2 L.m (L.core seed b1' (b2.trans capT) (ok₁.earlier b2))
  have small (a : ℕ) (h1 : L.age t₀ < a) (h2 : a ≤ L.age t₁) : (Stamp.series e.j.s.plan.R f a).width < 4^ρ ∧ 4^ρ ≤ 4*(Stamp.series e.j.s.plan.R f a).width := by
    obtain ⟨N,b1,b2,b3,b4,b5⟩ := dates a h1 h2
    have r := F.digits seed ok rank ⟨b2,b3⟩
    rw [b5] at r
    obtain ⟨v,p⟩ := ph a h2
    refine ⟨sizeRank_le.mp r.le,?_⟩
    rw [←r]; exact pow_rank (p.pos.trans p.lo)
  -- what a stage shows after its count
  have shape (S v : ℕ) (h0 : L.age t₀ ≤ S) (v0 : 1 ≤ v) (h1 : Stamp.series e.j.s.plan.R f S = ⟨S,S+e.j.s.plan.R*v,v⟩) (h2 : S+e.j.s.plan.R*v ≤ L.age t₁) :
      ∃ w, v ≤ w ∧ w ≤ 2*v+1 ∧ w < 4^ρ ∧ 4^ρ ≤ 4*w ∧ ∀ a, S+e.j.s.plan.R*v/10 ≤ a+1 → a < S+e.j.s.plan.R*v → Stamp.series e.j.s.plan.R f a = ⟨S,S+e.j.s.plan.R*v,w⟩ := by
    have big := large v
    obtain ⟨x,y⟩ := Stamp.holds (R:=e.j.s.plan.R) (f:=f) (a:=S) (d:=S+e.j.s.plan.R*v/10-1) (by omega) (by rw [h1]; change _ < S+e.j.s.plan.R*v; omega)
    rw [h1] at x y
    change _ = S at x
    change _ = S+e.j.s.plan.R*v at y
    obtain ⟨u,p⟩ := ph (S+e.j.s.plan.R*v/10-1) (by omega)
    have same : u = v := by
      have := p.span
      rw [x,y] at this
      exact Nat.eq_of_mul_eq_mul_left R1 (by omega)
    subst same
    obtain ⟨s1,s2⟩ := small (S+e.j.s.plan.R*u/10-1) (by omega) (by omega)
    refine ⟨_,p.lo,p.hi,s1,s2,fun a h3 h4 => ?_⟩
    rw [Stamp.persist (a:=S+e.j.s.plan.R*u/10-1) (by omega) (by rw [y]; exact h4) (by rw [p.span_gate,x]; omega)]
    have pack : ∀ z : Stamp, z.start = S → z.limit = S+e.j.s.plan.R*u → z = ⟨S,S+e.j.s.plan.R*u,z.width⟩ := by
      rintro ⟨x,y,z⟩ h1 h2; change x = S at h1; change y = _ at h2; rw [h1,h2]
    exact pack _ x y
  have next (S v w : ℕ) (v0 : 1 ≤ v) (h : ∀ a, S+e.j.s.plan.R*v/10 ≤ a+1 → a < S+e.j.s.plan.R*v → Stamp.series e.j.s.plan.R f a = ⟨S,S+e.j.s.plan.R*v,w⟩) :
      Stamp.series e.j.s.plan.R f (S+e.j.s.plan.R*v) = ⟨S+e.j.s.plan.R*v,S+e.j.s.plan.R*v+e.j.s.plan.R*w,w⟩ := by
    have big := large v
    have h1 := h (S+e.j.s.plan.R*v-1) (by omega) (by omega)
    have := Stamp.turn (R:=e.j.s.plan.R) (f:=f) (a:=S+e.j.s.plan.R*v-1) (by rw [h1]; change _ < S+e.j.s.plan.R*v; omega) (by
      rw [h1]; unfold Stamp.gate; change S+(S+e.j.s.plan.R*v-S)/10 ≤ _; omega)
    rw [h1] at this
    exact this
  -- the first stage which begins in the span
  obtain ⟨S₀,v₀,hS₀,hS₁,hv₀,hv₁,hσ⟩ : ∃ S v, L.age t₀ ≤ S ∧ S ≤ L.age t₀ + e.j.s.plan.R*4^ρ ∧ 1 ≤ v ∧ v < 4^ρ ∧ Stamp.series e.j.s.plan.R f S = ⟨S,S+e.j.s.plan.R*v,v⟩ := by
    have tag₀ : L.tag t₀ = Stamp.series e.j.s.plan.R f (L.age t₀) := book t₀ F.span L.m (L.core seed F.lo (F.span.trans capT) ok)
    have mono := Run.agesTo seed L F.lo F.span capT ok₁
    obtain ⟨u,p⟩ := ph _ mono
    have big := large u
    have sp := p.span
    have aft := p.after
    have bef := p.before
    have pos := p.pos
    have r0 : (Stamp.series e.j.s.plan.R f (L.age t₀)).width < 4^ρ := by rw [←tag₀]; exact sizeRank_le.mp rank.le
    have ul := p.lo
    have su := scale u (4^ρ) (by omega)
    set Z := Stamp.series e.j.s.plan.R f (L.age t₀) with hZ
    obtain ⟨a,ha⟩ : ∃ a, Z.limit = a+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    obtain ⟨x,y⟩ := Stamp.holds (R:=e.j.s.plan.R) (f:=f) (a:=L.age t₀) (d:=a) (by omega) (by rw [←hZ]; omega)
    rw [←hZ] at x y
    obtain ⟨u',p'⟩ := ph a (by omega)
    have := Stamp.turn (R:=e.j.s.plan.R) (f:=f) (a:=a) (by rw [y]; omega) (by rw [p'.span_gate,x]; have := p'.span; rw [x,y] at this; omega)
    rw [y] at this
    have wpos := p'.pos.trans p'.lo
    refine ⟨Z.limit,_,by omega,by omega,wpos,?_,this⟩
    rcases Nat.lt_or_ge (L.age t₀) a with h|h
    · exact (small a h (by omega)).1
    · obtain rfl : a = L.age t₀ := by omega
      exact r0
  obtain ⟨w₀,q1,q2,q3,q4,q5⟩ := shape S₀ v₀ hS₀ hv₀ hσ (by have := scale v₀ (4^ρ) hv₁.le; omega)
  -- the stages one after the other
  have chain : ∀ k ≤ 5, ∃ S v w a, L.age t₀ ≤ S ∧ S ≤ L.age t₀ + (k+1)*(e.j.s.plan.R*4^ρ) ∧ 1 ≤ v ∧ v ≤ w ∧ w ≤ 2*v+1 ∧ w < 4^ρ ∧
      (∀ b, S+e.j.s.plan.R*v/10 ≤ b+1 → b < S+e.j.s.plan.R*v → Stamp.series e.j.s.plan.R f b = ⟨S,S+e.j.s.plan.R*v,w⟩) ∧ 3^a*w₀ ≤ 2^a*w ∧
      (k ≤ a ∨ k ≤ a+1 ∧ ∃ (r : Bool) (i : Address e.j.s) (s : Time), i.val = germEnd e.j.s r ∧ stands L.round L.c i s ∧
        (↑(L.b+1):Time) ≤ s ∧ s ≤ t₁ ∧ L.age s ≤ S) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨S₀,v₀,w₀,0,hS₀,by omega,hv₀,q1,q2,q3,q5,by simp,.inl le_rfl⟩
    | succ k ih =>
      intro k5
      obtain ⟨S,v,w,a,s1,s2,v0,vw,wv,w4,post,pw,ends⟩ := ih (by omega)
      have k6 : (k+1)*(e.j.s.plan.R*4^ρ) ≤ 5*(e.j.s.plan.R*4^ρ) := Nat.mul_le_mul_right _ (by omega)
      have v4 := scale v (4^ρ) (by omega)
      have w4' := scale w (4^ρ) w4.le
      have b0 := large w
      have b1 := large v
      have b2 := scale v w vw
      have b3 : e.j.s.plan.R*w ≤ 2*(e.j.s.plan.R*v) + e.j.s.plan.R := by
        calc _ ≤ e.j.s.plan.R*(2*v+1) := Nat.mul_le_mul_left _ wv
          _ = _ := by ring
      have b4 := scale 1 v v0
      have expand : (e.j.s.plan.R+230)*w = e.j.s.plan.R*w+230*w := by ring
      -- the end of the growing time
      obtain ⟨T,T1,T2,T3,T4,T5⟩ := dates ((10*(S+e.j.s.plan.R*v)-(e.j.s.plan.R+230)*w-1)/10) (by omega) (by omega)
      have okT := ok₁.earlier T3
      have capN := T3.trans capT
      have tagT := post ((10*(S+e.j.s.plan.R*v)-(e.j.s.plan.R+230)*w-1)/10) (by omega) (by omega)
      rw [←T5] at tagT
      have hS : (L.tag T).start = S := by rw [tagT]
      have hw : (L.tag T).width = w := by rw [tagT]
      have hl : (L.tag T).limit = S+e.j.s.plan.R*v := by rw [tagT]
      have pT : Phase e.j.s.plan.R (L.age T) (L.tag T) v := by
        obtain ⟨u,p⟩ := ph (L.age T) (by omega)
        rw [T4,←T5,←T4] at p
        have := p.span
        rw [hS,hl] at this
        obtain rfl : u = v := Nat.eq_of_mul_eq_mul_left R1 (by omega)
        exact p
      have bT := bit T ⟨T2,T3⟩ (by omega) (by omega)
      have mid18 : |L.c - e.x| ≤ 63*big (installed g).plan e.j.n := by have := F.mid; have := unitB e; omega
      -- the dates of the growing time
      have grow (s : Time) (h1 : (↑(L.b+1):Time) ≤ s) (h2 : s ≤ T) (h3 : 20*S+3*(e.j.s.plan.R*w) ≤ 20*L.age s) :
          s ∈ Set.Icc t₀ t₁ ∧ (L.tag s).start = S ∧ (L.tag s).width = w ∧ Phase e.j.s.plan.R (L.age s) (L.tag s) v := by
        have m := Run.agesTo seed L h1 h2 capN okT
        have h4 : t₀ ≤ s := by
          by_contra! no
          have := Run.agesTo seed L h1 no.le (F.span.trans capT) ok
          omega
        have tg : L.tag s = Stamp.series e.j.s.plan.R f (L.age s) := book s (h2.trans T3) L.m (L.core seed h1 (h2.trans capN) (okT.earlier h2))
        have sh := post (L.age s) (by omega) (by omega)
        obtain ⟨u,p⟩ := ph (L.age s) (by omega)
        have := p.span
        rw [sh] at this
        obtain rfl : u = v := Nat.eq_of_mul_eq_mul_left R1 (by change S+e.j.s.plan.R*v = S+e.j.s.plan.R*u at this; omega)
        rw [tg]
        exact ⟨⟨h4,h2.trans T3⟩,by rw [sh],by rw [sh],p⟩
      have rk (s : Time) (h : s ∈ Set.Icc t₀ t₁) (hw' : (L.tag s).width = w) : sizeRank w = ρ := by
        rw [←hw']; exact F.digits seed ok rank h
      have rw' := rk T ⟨T2,T3⟩ hw
      obtain ⟨x,y,sx,sy,xc,yc,dx,dy,all,gain,both⟩ := L.stretch (S:=S) (w:=w) (v:=v) seed T1 ((add_le_add_left T3 _).trans F.cap) okT pT hS hw
        (by rw [T4]; omega) (by rw [T4]; omega) bT F.mid
        (fun s h1 h2 h3 i st rv => by
          obtain ⟨h4,h5,h6,h7⟩ := grow s h1 h2 h3
          have okS := ok₁.earlier h4.2
          have capS := h4.2.trans capT
          obtain ⟨m1,m2,m3⟩ := L.mature seed h1 capS okS h7 (by rw [h5,h6]; exact h3) st
          have b := bit s h4 (by omega) (by omega)
          have := L.called (w:=w) seed ((add_le_add_left h4.2 _).trans F.cap) okS mid18 st rv (m1.trans h6) (m2.trans b) (m3.trans_eq h6) (by omega)
          rw [rw'] at this
          exact F.tall s h4 this)
        (fun i _ => by
          have D := F.dyed i
          exact ⟨capN,D.safe,fun x y hx hy s hs t ht => D.hue x y hx hy s (hs.trans T3) t (ht.trans T3)⟩)
        (fun s h1 h2 h3 x hx foe => by
          obtain ⟨h4,h5,h6,h7⟩ := grow s h1 h2 h3
          rcases foe.is seed (h4.2.trans capT) (by omega) hx with h|h|h
          · exact h
          · rw [rw'] at h; exact (F.loud s h4 h).elim
          · rw [rw'] at h; exact (F.tall s h4 h).elim)
      -- the next stage
      have k7 : (k+1+1)*(e.j.s.plan.R*4^ρ) = (k+1)*(e.j.s.plan.R*4^ρ) + e.j.s.plan.R*4^ρ := by ring
      have turn := next S v w v0 post
      obtain ⟨w',n1,n2,n3,n4,n5⟩ := shape (S+e.j.s.plan.R*v) w (by omega) (by omega) turn (by omega)
      -- the count
      obtain ⟨V,V1,V2,V3,V4,V5⟩ := dates (S+e.j.s.plan.R*v+e.j.s.plan.R*w/10) (by omega) (by omega)
      obtain ⟨q,Q1,Q2,Q3,Q4,Q5⟩ := dates (S+e.j.s.plan.R*v+e.j.s.plan.R*w/10-2) (by omega) (by omega)
      have tagV := n5 (S+e.j.s.plan.R*v+e.j.s.plan.R*w/10) (by omega) (by omega)
      rw [←V5] at tagV
      have gV : (L.tag V).gate = S+e.j.s.plan.R*v+e.j.s.plan.R*w/10 := by
        rw [tagV]; unfold Stamp.gate; change S+e.j.s.plan.R*v+(S+e.j.s.plan.R*v+e.j.s.plan.R*w-(S+e.j.s.plan.R*v))/10 = _; omega
      have qV : (q:Time) ≤ V := by
        by_contra! no
        have := Run.agesTo seed L V1 no.le (Q3.trans capT) (ok₁.earlier Q3)
        omega
      have Tq : (T:Time) + (2*w:ℕ)*e.j.s.high ≤ q := by
        by_contra! no
        have Tq' : (T:Time) ≤ q := by
          by_contra! no
          have := Run.agesTo seed L Q1 no.le capN okT
          omega
        have := spanMarch (e:=L.round) seed (Q3.trans capT) (ok₁.earlier Q3) (L.core seed T1 capN okT) Tq' (2*w) (no.le.trans (add_le_add_right
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left zero_le (by norm_num)) zero_le) _))
        change L.age q ≤ L.age T + 2*w at this
        omega
      have counted := L.counts (d:=w) seed V1 (V3.trans capT) (ok₁.earlier V3) (by rw [gV]; omega) sx sy xc yc dx dy Tq qV (by rw [gV]; omega) Q1
        (by rw [tagV]; change S+e.j.s.plan.R*v < _; omega)
      rw [tagV] at counted
      change y.val-x.val+1 ≤ (w':ℤ) at counted
      have step : 3*w+1 ≤ 2*w' → 3^(a+1)*w₀ ≤ 2^(a+1)*w' := by
        intro h
        calc 3^(a+1)*w₀ = 3*(3^a*w₀) := by ring
          _ ≤ 3*(2^a*w) := Nat.mul_le_mul_left _ pw
          _ = 2^a*(3*w) := by ring
          _ ≤ 2^a*(2*w') := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      have same : 3^a*w₀ ≤ 2^a*w' := pw.trans (Nat.mul_le_mul_left _ n1)
      have base : L.age t₀ ≤ S+e.j.s.plan.R*v ∧ S+e.j.s.plan.R*v ≤ L.age t₀ + (k+1+1)*(e.j.s.plan.R*4^ρ) ∧ 1 ≤ w := ⟨by omega,by omega,by omega⟩
      have cast : ((k+1:ℕ):ℕ)+1 = k+1+1 := rfl
      have late : L.age T ≤ S+e.j.s.plan.R*v := by omega
      rcases ends with ka|⟨ka,r,i,s,h1,h2,h3,h4,h5⟩
      · rcases gain with h|h|h
        · exact ⟨S+e.j.s.plan.R*v,w,w',a+1,base.1,base.2.1,base.2.2,n1,n2,n3,n5,step (by omega),.inl (by omega)⟩
        · exact ⟨S+e.j.s.plan.R*v,w,w',a,base.1,base.2.1,base.2.2,n1,n2,n3,n5,same,.inr ⟨by omega,false,x,T,h,sx,T1,T3,late⟩⟩
        · exact ⟨S+e.j.s.plan.R*v,w,w',a,base.1,base.2.1,base.2.2,n1,n2,n3,n5,same,.inr ⟨by omega,true,y,T,h,sy,T1,T3,late⟩⟩
      · have sT : s ≤ T := by
          by_contra! no
          have := Run.agesTo seed L T1 no.le (h4.trans capT) (ok₁.earlier h4)
          omega
        rcases both s r i h1 h3 sT (by omega) h2 with h|⟨hx,hy⟩
        · exact ⟨S+e.j.s.plan.R*v,w,w',a+1,base.1,base.2.1,base.2.2,n1,n2,n3,n5,step (by omega),.inr ⟨by omega,r,i,s,h1,h2,h3,h4,by omega⟩⟩
        · -- both arms are full
          exfalso
          obtain ⟨Z,Z1,Z2,Z3,Z4,Z5⟩ := dates (S+e.j.s.plan.R*v+e.j.s.plan.R*w/2) (by omega) (by omega)
          have tagZ := n5 (S+e.j.s.plan.R*v+e.j.s.plan.R*w/2) (by omega) (by omega)
          rw [←Z5] at tagZ
          have cap5 : (L.tag Z).width ≤ 5*e.j.s.Q :=
            (stampWidth _).trans_le (Nat.lt_succ_iff.mp (e.j.data (body e.j L.c L.m.val) Z).core.val.size.isLt)
          refine L.unfull seed Z1 ((add_le_add_left Z3 _).trans F.cap) (ok₁.earlier Z3) ?_ ?_
          · unfold Life.edge Stamp.gate
            rw [tagZ,Z4]
            change ¬((_ ≤ S+e.j.s.plan.R*v+70000*w' ∨ S+e.j.s.plan.R*v+e.j.s.plan.R*w ≤ _+600000*w') ∨ S+e.j.s.plan.R*v ≤ _ ∧
              S+e.j.s.plan.R*v+(S+e.j.s.plan.R*v+e.j.s.plan.R*w-(S+e.j.s.plan.R*v))/10 ≤ _ ∧ _ ≤ S+e.j.s.plan.R*v+(S+e.j.s.plan.R*v+e.j.s.plan.R*w-(S+e.j.s.plan.R*v))/10+70000*w')
            omega
          · rw [tagZ] at cap5 ⊢
            change w' = _
            change w' ≤ _ at cap5
            change y.val = 3*(e.j.s.Q:ℤ)-1 at hy
            change x.val = -2*(e.j.s.Q:ℤ) at hx
            omega
  obtain ⟨S,v,w,a,_,_,_,_,_,w4,_,pw,ends⟩ := chain 5 le_rfl
  have a4 : 4 ≤ a := by rcases ends with h|⟨h,_⟩ <;> omega
  have := powers a a4
  have h1 : 4*(3^a*w₀) ≤ 4*(2^a*w) := Nat.mul_le_mul_left _ pw
  have h2 : 4*(2^a*w) < 4*2^a*4^ρ := by
    calc _ = 4*2^a*w := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left w4 (by positivity)
  have h3 : 4*2^a*4^ρ ≤ 3^a*(4*w₀) := Nat.mul_le_mul this q4
  have h4 : 3^a*(4*w₀) = 4*(3^a*w₀) := by ring
  omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Still.short
