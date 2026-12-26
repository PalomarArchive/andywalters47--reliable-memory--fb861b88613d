module

public import Race.Rise
public import Race.Order
public import Race.Link

/-! §21.11. One attempt. At first every toss near by is 0, for the time of some stages; then the tosses of one home H are 1
and all the others 0. Then, before some more stages are over, a home with more digits comes near H. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m x y : Address e.j.s} {r D : Bool} {a b q s t u T t₀ t₁ t₂ σ : Time} {L : Life e} {S v w d X ρ : ℕ}

/-- From σ on the homes with ρ digits near c, other than the one at c, toss 0. -/
structure Hush (e : Round g) (c : ℤ) (ρ : ℕ) (σ t₀ t₁ : Time) : Prop where
  stage : ∀ (M : Life e) (a : Time), (↑(M.b+1):Time) ≤ a → a ≤ t₁ → M.sound a → (M.tag a).start < M.age a →
    sizeRank (M.tag a).width = ρ → M.c ≠ c → |M.c - c| ≤ ((91*4^ρ:ℕ):ℤ)*e.j.s.B → σ ≤ a →
    ((↑(M.b+1):Time) ≤ σ → M.age σ < (M.tag a).start) → (face e M.c M.m a).bit = false

theorem Hush.loud (F : Hush e c ρ σ t₀ t₁) (seed : Seeded) (cap : t₁ ≤ e.stop)
    (wait : σ + (400*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high ≤ t₀) (s0 : t₀ ≤ s) (s1 : s ≤ t₁) : ¬Loud e c 91 ρ s := by
  have H : (0:Time) < e.j.s.high := zero_lt_one.trans_le (high_one e)
  rintro ⟨M,a,lo,as,sa,ok,start,rank,bit,ne,near',_⟩
  · have cap₁ := as.trans s1
    have capA := cap₁.trans cap
    have split : ((400*(e.j.s.plan.R*4^ρ):ℕ):Time)*e.j.s.high = (200*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high + (200*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high := by
      push_cast; ring
    have far : σ + (200*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high ≤ a := by
      rw [split,←add_assoc] at wait
      exact le_of_add_le_add_right ((wait.trans s0).trans sa)
    have σa : σ ≤ a := le_self_add.trans far
    have := F.stage M a lo cap₁ ok start rank ne near' σa fun h => by
      by_contra! no
      have sl := M.slow seed h σa capA ok
      obtain ⟨_,_,f,v,_,tg,ph,_⟩ := M.view seed lo capA ok
      have w4 : (M.tag a).width < 4^ρ := sizeRank_le.mp rank.le
      have sp : (M.tag a).limit = (M.tag a).start+e.j.s.plan.R*v := by rw [tg]; exact ph.span
      have vw : v ≤ (M.tag a).width := by rw [tg]; exact ph.lo
      have en : M.age a ≤ (M.tag a).limit := by rw [tg]; exact ph.before.le
      have r1 : e.j.s.plan.R*v ≤ e.j.s.plan.R*4^ρ := Nat.mul_le_mul_left _ (by omega)
      have r2 : 10^30*4^ρ ≤ e.j.s.plan.R*4^ρ := Nat.mul_le_mul_right _ (vast' g)
      have r3 : 1 ≤ 4^ρ := Nat.one_le_pow _ _ (by norm_num)
      have : 132*(M.age a - M.age σ + 2*(M.tag a).width+4) < 200*(e.j.s.plan.R*4^ρ) := by omega
      exact absurd (far.trans sl) (not_le.mpr (add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr this) H) _))
    rw [bit] at this
    exact Bool.noConfusion this

/-- §21.11. The main part of an attempt: a home which is not disturbed and whose tosses are 1 cannot keep its digits so long. -/
theorem Still.over (F : Still L ρ t₀ t₁) (seed : Seeded) (long : t₀ + (1300*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high ≤ t₁)
    (ok : L.sound t₀) (rank : sizeRank (L.tag t₀).width = ρ)
    (one : ∀ t ∈ Set.Icc t₀ t₁, L.age t₀ ≤ (L.tag t).start → (L.tag t).start < L.age t → (face e L.c L.m t).bit = true) : False := by
  have H : (0:Time) < e.j.s.high := zero_lt_one.trans_le (high_one e)
  have short := F.short seed ok rank one
  have ok₁ := F.whole seed ok rank
  have sl := L.slow seed F.lo F.span (le_self_add.trans F.cap) ok₁
  have w4 := sizeRank_le.mp (F.digits seed ok rank ⟨F.span,le_rfl⟩).le
  have r2 : 10^30*4^ρ ≤ e.j.s.plan.R*4^ρ := Nat.mul_le_mul_right _ (vast' g)
  have r3 : 1 ≤ 4^ρ := Nat.one_le_pow _ _ (by norm_num)
  have : 132*(L.age t₁ - L.age t₀ + 2*(L.tag t₁).width+4) < 1300*(e.j.s.plan.R*4^ρ) := by omega
  exact absurd (long.trans sl) (not_le.mpr (add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr this) H) _))

theorem Still.later (F : Still L ρ t₀ t₁) (a : t₀ ≤ s) (b : s ≤ t₁) : Still L ρ s t₁ :=
  ⟨F.lo.trans a,b,F.cap,F.mid,F.dyed,fun u h => F.loud u ⟨a.trans h.1,h.2⟩,fun u h => F.tall u ⟨a.trans h.1,h.2⟩⟩

theorem Still.sooner (F : Still L ρ t₀ t₁) (a : t₀ ≤ s) (b : s ≤ t₁) : Still L ρ t₀ s :=
  ⟨F.lo,a,(add_le_add_left b _).trans F.cap,F.mid,fun i => (F.dyed i).sooner b,fun u h => F.loud u ⟨h.1,h.2.trans b⟩,
    fun u h => F.tall u ⟨h.1,h.2.trans b⟩⟩

/-- §21.11. An attempt. The home is chosen at t₀, and its tosses are 1 from t₂ on. -/
theorem Life.gains (F : Hush e L.c ρ σ t₀ t₁) (seed : Seeded) (lo : (↑(L.b+1):Time) ≤ t₀)
    (cap : t₁ + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (mid : |L.c - e.x| ≤ 62*big (installed g).plan e.j.n)
    (dyed : ∀ i : Address e.j.s, Dyed e (body e.j L.c i.val) t₁)
    (wait : σ + (400*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high ≤ t₀) (t₀₂ : t₀ ≤ t₂) (long : t₂ + (1300*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high ≤ t₁)
    (ok : L.sound t₀) (rank : sizeRank (L.tag t₀).width = ρ)
    (one : ∀ t ∈ Set.Icc t₂ t₁, L.sound t → sizeRank (L.tag t).width = ρ → L.age t₂ ≤ (L.tag t).start → (L.tag t).start < L.age t →
      (face e L.c L.m t).bit = true) :
    ∃ s ∈ Set.Icc t₀ t₁, Taller e L.c ρ s := by
  by_contra! no
  have t₂₁ : t₂ ≤ t₁ := le_self_add.trans long
  have still : Still L ρ t₀ t₁ := ⟨lo,t₀₂.trans t₂₁,cap,mid,dyed,fun s h => F.loud seed (le_self_add.trans cap) wait h.1 h.2,no⟩
  exact (still.later t₀₂ t₂₁).over seed long ((still.sooner t₀₂ t₂₁).whole seed ok rank) (still.digits seed ok rank ⟨t₀₂,t₂₁⟩)
    fun t h => one t h ((still.sooner (t₀₂.trans h.1) h.2).whole seed ok rank) (still.digits seed ok rank ⟨t₀₂.trans h.1,h.2⟩)

open Race.Follow (spread)
open Race.Link (world)

/-- The world of the climb: homes with their digits. -/
abbrev ladder (e : Round g) : Race.Ascent.World := world (homes e) 1200

/-- How far a home with k digits reaches, and its calls. -/
def armFar (e : Round g) (k : ℕ) : ℝ := armOf e (21*4^(k/2))+1

theorem armFar_run (j : Run e) : (homes e).reach j ≤ armFar e ((homes e).dig j) := by
  have h1 : (homes e).reach j = (armOf e j.size:ℝ)+1 := rfl
  have h2 : (homes e).dig j = 2*sizeRank j.size := rfl
  rw [h1,h2,armFar,Nat.mul_div_cancel_left _ two_pos]
  have := sizeRank_le.mp (le_refl (sizeRank j.size))
  have := armOf_mono (e:=e) (by omega : j.size ≤ 21*4^sizeRank j.size)
  exact add_le_add_left (Nat.cast_le.mpr this) 1

theorem four_pow (ρ : ℕ) : (2:ℝ)^(2*ρ) = 4^ρ := by rw [pow_mul]; norm_num

theorem clockOf_time (e : Round g) (s : Time) : clockOf e ((s:ℝ)/unit e) = s := by
  unfold clockOf
  rw [div_mul_cancel₀ _ (unit_pos e).ne',Real.toNNReal_coe]

/-- An attempt which is not spoiled. H is the home chosen at the date `t+3201*4^ρ`; its tosses are 1
from `t+3202*4^ρ` on, and the others 0 from `t+4^ρ` on. -/
theorem attempt (seed : Seeded) {T₁ : ℝ} (capT : T₁*unit e + 12288*(e.j.s.Q:ℝ)*(e.j.s.high:ℝ) ≤ (e.stop:ℝ)) {K ρ : ℕ}
    (low : 2*ρ ≤ K) {z t : ℝ} (now : (ladder e).home (2*ρ) z t) (late : 8401*2^K ≤ t)
    (cap : t+13602*4^ρ ≤ T₁)
    (room : ∀ y : ℝ, |y-z| ≤ 5*spread 1200*2^K → |y*e.j.s.B - e.x| ≤ 62*(big (installed g).plan e.j.n:ℝ))
    (dyed : ∀ L : Life e, |(L.c:ℝ)/e.j.s.B - z| ≤ spread 1200*2^K → ∀ i : Address e.j.s, Dyed e (body e.j L.c i.val) (clockOf e (t+13602*4^ρ)))
    (pick : ∀ P : Life e → Prop, P = (fun L => (↑(L.b+1:ℕ):Time) ≤ clockOf e (t+3201*4^ρ) ∧ L.sound (clockOf e (t+3201*4^ρ)) ∧
        sizeRank (L.tag (clockOf e (t+3201*4^ρ))).width = ρ ∧ |(L.c:ℝ)/e.j.s.B - z| ≤ spread 1200*2^(2*ρ)) → (∃ L, P L) →
      ∃ L, P L ∧ Hush e L.c ρ (clockOf e (t+4^ρ)) (clockOf e (t+3201*4^ρ)) (clockOf e (t+13602*4^ρ)) ∧
        ∀ u ∈ Set.Icc (clockOf e (t+3202*4^ρ)) (clockOf e (t+13602*4^ρ)), L.sound u → sizeRank (L.tag u).width = ρ →
          L.age (clockOf e (t+3202*4^ρ)) ≤ (L.tag u).start → (L.tag u).start < L.age u → (face e L.c L.m u).bit = true) :
    (∃ k' y, 2*ρ < k' ∧ k' ≤ K ∧ (ladder e).home k' y (t+13602*4^ρ) ∧ |y-z| ≤ 4*spread 1200*2^k') ∨
      (ladder e).tall K (4*spread 1200) (armFar e) z t (t+13602*4^ρ) := by
  have law := laws seed capT
  have p4 : (1:ℝ) ≤ 4^ρ := one_le_pow₀ (by norm_num)
  have pK : (4:ℝ)^ρ ≤ 2^K := by rw [←four_pow]; exact pow_le_pow_right₀ (by norm_num) low
  have K1 : (1:ℝ) ≤ 2^K := p4.trans pK
  have B0 : (0:ℝ) < e.j.s.B := by exact_mod_cast (limits e.j.s).2.1
  have U := unit_pos e
  have H1 : (1:ℝ) ≤ e.j.s.high := by exact_mod_cast high_one e
  have R0 : (10:ℝ)^30 ≤ e.j.s.plan.R := by exact_mod_cast vast' g
  have t0 : 0 ≤ t := (by positivity : (0:ℝ) ≤ 8401*2^K).trans late
  have sp : ((spread 1200:ℕ):ℝ) = 24008 := by norm_num [spread]
  have inner (y : ℝ) (h : |y-z| ≤ 5*spread 1200*2^K) : central e y := (room y h).trans (by
    have : (0:ℝ) ≤ big (installed g).plan e.j.n := Nat.cast_nonneg _
    linarith)
  -- a home with more digits at the middle date
  have more {k' : ℕ} {y : ℝ} (lt : 2*ρ < k') (home : (ladder e).home k' y (t+3201*4^ρ)) (kK : k' ≤ K) (d : |y-z| ≤ spread 1200*2^k') :
      (∃ k' y, 2*ρ < k' ∧ k' ≤ K ∧ (ladder e).home k' y (t+13602*4^ρ) ∧ |y-z| ≤ 4*spread 1200*2^k') ∨
        (ladder e).tall K (4*spread 1200) (armFar e) z t (t+13602*4^ρ) := by
    have a1 : (2:ℝ)^(2*ρ) ≤ 2^k' := pow_le_pow_right₀ (by norm_num) lt.le
    rw [four_pow] at a1
    have a2 : (2:ℝ)^k' ≤ 2^K := pow_le_pow_right₀ (by norm_num) kK
    rcases Race.Link.keep law (f:=armFar e) (fun j _ => armFar_run j) 2 kK home (t':=t+13602*4^ρ) (by push_cast; linarith)
        (fun x hx => inner x (by have := abs_sub_le x y z; rw [sp] at *; push_cast at hx; linarith)) (by linarith) (by push_cast; linarith) cap with
      ⟨k₂,y₂,a,b,h,d₂⟩|⟨k₂,y₂,s,h,a,s1,s2,d₂⟩
    · refine .inl ⟨k₂,y₂,lt.trans_le a,b,h,?_⟩
      have a3 : (2:ℝ)^k' ≤ 2^k₂ := pow_le_pow_right₀ (by norm_num) a
      have := abs_sub_le y₂ y z
      rw [sp] at *; push_cast at d₂; linarith
    · refine .inr ⟨k₂,y₂,s,h,a,by linarith,s2,?_⟩
      have := abs_sub_le y₂ y z
      rw [sp] at *; push_cast at d₂; linarith
  -- a run with too many digits
  have tall {j : Run e} {s : ℝ} (hi : K < 2*sizeRank j.size) (s0 : t ≤ s) (s1 : s ≤ t+13602*4^ρ) (js : (homes e).start j ≤ s)
      (sj : s ≤ (homes e).start j+5*(1200:ℕ)*2^(2*sizeRank j.size)) (d : |(j.L.c:ℝ)/e.j.s.B - z| ≤ 4*spread 1200*2^K + armFar e (2*sizeRank j.size)) :
      (ladder e).tall K (4*spread 1200) (armFar e) z t (t+13602*4^ρ) :=
    ⟨_,_,s,⟨j,trivial,rfl,rfl,js,sj⟩,hi,s0,s1,d⟩
  have armPos (k : ℕ) : 0 ≤ armFar e k := by unfold armFar; positivity
  have scale (n : ℕ) (a b : ℝ) (a0 : 0 ≤ a) (h : a+8*n*4^ρ = b) :
      clockOf e a + (n*(e.j.s.plan.R*4^ρ):ℕ)*e.j.s.high = clockOf e b := by
    rw [←NNReal.coe_inj]
    push_cast
    rw [clockOf_coe e a0,clockOf_coe e (by rw [←h]; positivity),←h]
    unfold unit; ring
  have capT' : clockOf e (t+13602*4^ρ) + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop := by
    rw [←NNReal.coe_le_coe]
    push_cast
    rw [clockOf_coe e (by positivity)]
    have := mul_le_mul_of_nonneg_right cap U.le
    linarith
  have t₀t₁ : clockOf e (t+3201*4^ρ) ≤ clockOf e (t+13602*4^ρ) := clockOf_mono e (by linarith)
  have capU := le_self_add.trans capT'
  have capM := t₀t₁.trans capU
  rcases Race.Link.keep law (f:=armFar e) (fun j _ => armFar_run j) 0 low now (t':=t+3201*4^ρ) (by push_cast; linarith)
      (fun x hx => inner x (by rw [sp] at *; push_cast at hx; linarith)) (by linarith) (by rw [four_pow]; push_cast; linarith) (by linarith) with
    ⟨k',y,kk,kK,home,d⟩|⟨k₂,y₂,s,h,a,s1,s2,d₂⟩
  swap
  · refine .inr ⟨k₂,y₂,s,h,a,s1,by linarith,?_⟩
    rw [sp] at *; push_cast at d₂; linarith
  have d' : |y-z| ≤ spread 1200*2^k' := by simpa using d
  rcases kk.lt_or_eq with lt|rfl
  · exact more lt home kK d'
  obtain ⟨i,_,dig,rfl,si,ei,whole⟩ := home
  have ok : i.L.sound (clockOf e (t+3201*4^ρ)) := not_not.mp whole
  have nt : (i.n:Time) ≤ clockOf e (t+3201*4^ρ) := by rw [←clockOf_nat e i.n]; exact clockOf_mono e si
  have lo : (↑(i.L.b+1):Time) ≤ clockOf e (t+3201*4^ρ) := (Nat.cast_le.mpr i.lo).trans nt
  obtain ⟨j,jL,j1,j2,size,_⟩ := i.L.runAt seed lo capM ok
  have grown : i.size ≤ j.size := by
    rw [size]
    obtain ⟨_,_,f,_,book,_⟩ := i.L.view seed lo capM ok
    have := centerMonotone (e:=i.L.round) seed capM ok book i.L.born.mid (i.L.core seed (by exact_mod_cast i.lo) i.cap i.ok) nt
    exact ((stampWidth _).trans_le this).trans_eq (stampWidth _).symm
  have ri : sizeRank i.size = ρ := by have : 2*sizeRank i.size = 2*ρ := dig; omega
  have js : (homes e).start j ≤ t+3201*4^ρ := by
    change (j.n:ℝ)/unit e ≤ _
    rw [div_le_iff₀ U,←clockOf_coe e (by positivity)]; exact_mod_cast j1
  have sj : t+3201*4^ρ ≤ (homes e).stop j := by
    change _ ≤ (j.stop:ℝ)/unit e
    rw [le_div_iff₀ U,←clockOf_coe e (by positivity)]; exact_mod_cast j2.le
  have dj : |(j.L.c:ℝ)/e.j.s.B - z| ≤ spread 1200*2^(2*ρ) := by rw [jL]; exact d'
  rcases (ri.symm.trans_le (sizeRank_mono grown)).lt_or_eq with up|same
  · have a1 : (2:ℝ)^(2*ρ) ≤ 2^(2*sizeRank j.size) := pow_le_pow_right₀ (by norm_num) (by omega)
    by_cases hi : 2*sizeRank j.size ≤ K
    · refine more (show 2*ρ < 2*sizeRank j.size by omega) ⟨j,trivial,rfl,rfl,js,sj,not_not.mpr (by rw [jL]; exact ok)⟩ hi (dj.trans ?_)
      exact mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg _)
    · refine .inr (tall (not_le.mp hi) (by linarith) (by linarith) js ?_ ?_)
      · have : (homes e).stop j - (homes e).start j ≤ ((1200:ℕ):ℝ)*2^(2*sizeRank j.size) := law.short j trivial
        have : (0:ℝ) < 2^(2*sizeRank j.size) := by positivity
        push_cast at *; linarith
      · have := armPos (2*sizeRank j.size)
        rw [four_pow] at dj
        rw [sp] at *; linarith
  obtain ⟨L,⟨l1,l2,l3,l4⟩,hush,one⟩ := pick _ rfl ⟨i.L,lo,ok,by rw [←size]; exact same.symm,d'⟩
  rw [four_pow] at l4
  have mid : |L.c - e.x| ≤ 62*big (installed g).plan e.j.n := by
    have := room _ (l4.trans (by rw [sp]; linarith))
    rw [div_mul_cancel₀ _ B0.ne'] at this
    exact_mod_cast this
  obtain ⟨s,⟨s0,s1⟩,ev⟩ := L.gains hush seed l1 capT' mid (dyed L (l4.trans (by rw [sp]; linarith)))
    (scale 400 _ _ (by positivity) (by push_cast; ring)).le (clockOf_mono e (by linarith)) (scale 1300 _ _ (by positivity) (by push_cast; ring)).le l2 l3 one
  have s0' : t+3201*4^ρ ≤ (s:ℝ)/unit e := by
    rw [le_div_iff₀ U,←clockOf_coe e (by positivity)]; exact_mod_cast s0
  have s1' : (s:ℝ)/unit e ≤ t+13602*4^ρ := by
    rw [div_le_iff₀ U,←clockOf_coe e (by positivity)]; exact_mod_cast s1
  obtain ⟨l,a,n1,n2,as,sa,more',near'⟩ := ev
  -- a taller home near by
  have lsize : l.size < 4^sizeRank l.size := sizeRank_le.mp le_rfl
  have near₁ : |(l.L.c:ℝ)/e.j.s.B-(L.c:ℝ)/e.j.s.B| ≤ 4^ρ+armOf e (21*l.size)+6 := by
    rw [←sub_div,abs_div,abs_of_pos B0,div_le_iff₀ B0]
    have h1 : |(l.L.c:ℝ)-L.c| ≤ ((armOf e (4^ρ):ℝ)+armOf e (21*l.size)+6)*e.j.s.B := by exact_mod_cast near'
    have h2 : (armOf e (4^ρ):ℝ) ≤ 4^ρ := by exact_mod_cast armOf_le (e:=e) (4^ρ)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) B0.le)
  have near₂ := abs_sub_le ((l.L.c:ℝ)/e.j.s.B) ((L.c:ℝ)/e.j.s.B) z
  have la : (homes e).start l ≤ (a:ℝ)/unit e := by
    change (l.n:ℝ)/unit e ≤ _
    exact div_le_div_of_nonneg_right (by exact_mod_cast n1) U.le
  have al : (a:ℝ)/unit e ≤ (homes e).stop l := div_le_div_of_nonneg_right (by exact_mod_cast n2) U.le
  have as' : (a:ℝ)/unit e ≤ (s:ℝ)/unit e := div_le_div_of_nonneg_right (by exact_mod_cast as) U.le
  have lr : (l.size:ℝ) ≤ 2^(2*sizeRank l.size) := by rw [four_pow]; exact_mod_cast lsize.le
  have sa' : (s:ℝ)/unit e ≤ (a:ℝ)/unit e + 2^(2*sizeRank l.size) := by
    rw [←sub_le_iff_le_add',←sub_div,div_le_iff₀ U]
    have h1 : (s:ℝ) ≤ a + 7500*l.size*e.j.s.high := by exact_mod_cast sa
    have h2 : (7500*(l.size:ℝ))*e.j.s.high ≤ (7500*2^(2*sizeRank l.size))*e.j.s.high := by gcongr
    have h3 : (7500*(2:ℝ)^(2*sizeRank l.size))*e.j.s.high ≤ 2^(2*sizeRank l.size)*unit e := by
      unfold unit
      have : (7500*8:ℝ)*(2^(2*sizeRank l.size)*e.j.s.high) ≤ e.j.s.plan.R*(2^(2*sizeRank l.size)*e.j.s.high) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) R0) (by positivity)
      linarith
    linarith
  by_cases hi : 2*sizeRank l.size ≤ K
  · have a1 : (4:ℝ)*4^ρ ≤ 2^(2*sizeRank l.size) := by
      rw [four_pow,mul_comm,←pow_succ]
      exact pow_le_pow_right₀ (by norm_num) more'
    have a2 : (2:ℝ)^(2*sizeRank l.size) ≤ 2^K := pow_le_pow_right₀ (by norm_num) hi
    have a4 : (armOf e (21*l.size):ℝ) ≤ 21*l.size := by exact_mod_cast armOf_le (e:=e) (21*l.size)
    have place : |(l.L.c:ℝ)/e.j.s.B - z| ≤ spread 1200*4^ρ+4^ρ+21*2^(2*sizeRank l.size)+6 := by linarith
    rcases Race.Link.from_run law l trivial hi la al (t':=t+13602*4^ρ) (by push_cast; linarith)
        (fun x hx => inner x (by
          have := abs_sub_le x ((l.L.c:ℝ)/e.j.s.B) z
          change |x-(l.L.c:ℝ)/e.j.s.B| ≤ _ at hx
          rw [sp] at *; linarith)) (as'.trans s1')
        (by change _ ≤ _+4*((1200:ℕ):ℝ)*2^(2*sizeRank l.size); push_cast; linarith) cap with
      ⟨k₂,y₂,a,b,h,d₂⟩|⟨j₂,_,a,b,h,d₂⟩
    · have a5 : (2:ℝ)^(2*sizeRank l.size) ≤ 2^k₂ := pow_le_pow_right₀ (by norm_num) a
      refine .inl ⟨k₂,y₂,lt_of_lt_of_le (show 2*ρ < 2*sizeRank l.size by omega) a,b,h,?_⟩
      have := abs_sub_le y₂ ((l.L.c:ℝ)/e.j.s.B) z
      change |y₂-(l.L.c:ℝ)/e.j.s.B| ≤ _ at d₂
      rw [sp] at *; linarith
    · refine .inr (tall a (by linarith) le_rfl b h ?_)
      have := abs_sub_le ((j₂.L.c:ℝ)/e.j.s.B) ((l.L.c:ℝ)/e.j.s.B) z
      change |(j₂.L.c:ℝ)/e.j.s.B-(l.L.c:ℝ)/e.j.s.B| ≤ _ at d₂
      have a6 : (homes e).reach j₂ ≤ armFar e (2*sizeRank j₂.size) := armFar_run j₂
      rw [sp] at *; linarith
  · refine .inr (tall (not_le.mp hi) (by linarith) s1' (la.trans as') ?_ ?_)
    · have : (homes e).stop l - (homes e).start l ≤ ((1200:ℕ):ℝ)*2^(2*sizeRank l.size) := law.short l trivial
      have : (0:ℝ) < 2^(2*sizeRank l.size) := by positivity
      push_cast at *; linarith
    · have a6 : (armOf e (21*l.size):ℝ) ≤ armFar e (2*sizeRank l.size) := by
        unfold armFar
        rw [Nat.mul_div_cancel_left _ two_pos]
        have : (armOf e (21*l.size):ℝ) ≤ armOf e (21*4^sizeRank l.size) := Nat.cast_le.mpr (armOf_mono (by omega))
        linarith
      rw [sp] at *; linarith

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Life.gains
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.attempt
