module

public import Race.Ground
public import Race.Station
public import Gacs.Paper.Frontier.HueHook
public import Gacs.Paper.Frontier.HueLines
public import Gacs.Paper.Frontier.HueBottom
public import Gacs.Paper.Frontier.CorridorInk

/-! §§21.4, 21.7. One color around the station up to the end of a round, however long the round is. Near a target which still waits
there is no arm and no member. So a front between two colors loses at most one cell (`HueFilm.Run.hook`), and the other color cannot come
from the hole or from outside to the middle of the clean side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section

namespace Pressure
open Control Cradle.Splice HueFilm
variable {g : Goal} {e : Round g} {y z : ℤ} {t u : Time}

theorem unitBig (e : Round g) : 0 < (e.j.s.B:ℤ) ∧ 400000000*(e.j.s.B:ℤ) ≤ big (installed g).plan e.j.n := by
  have pos := (unitB e).1
  have q : 400000000 ≤ e.j.s.Q := (huge g).trans (Nat.le_self_pow (by omega) _)
  have ratio : (e.j.s.Q:ℤ)*e.j.s.B = big (installed g).plan e.j.n := by exact_mod_cast (limits e.j.s).1.symm
  refine ⟨pos,?_⟩
  rw [←ratio]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast q) pos.le

/-- The start of a level above the bottom is late. -/
theorem lateStart (up : e.j.s.n ≠ 0) : 8*e.j.s.high ≤ (SelfOrg.start (installed g).plan e.j.n:Time) := by
  change 8*(Eleven.upper (installed g).plan.R e.j.n:Time) ≤ _
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show e.j.n ≠ 0 from up)
  have : 8*Eleven.upper (installed g).plan.R e.j.n ≤ SelfOrg.start (installed g).plan e.j.n := by
    rw [eq,start_next]
    norm_num [C₂,Twelve.span₀]; omega
  exact_mod_cast this

/-- 37 colonies on each side of the station. -/
theorem stationNear (h : |y-camp e| ≤ 37*broad e) : |y-e.x| ≤ 77*big (installed g).plan e.j.n := by
  have base : |camp e-e.x| ≤ 40*big (installed g).plan e.j.n := stationLoc _ _ _ _
  change |y-camp e| ≤ 37*big (installed g).plan e.j.n at h
  rw [abs_le] at *
  omega

theorem stationInner (h : |y-camp e| ≤ 37*broad e) : inner (installed g).plan e.j.n e.x y := by
  have := stationNear h
  have := (unitBig e)
  unfold inner
  rw [abs_le] at *
  constructor <;> omega

theorem stationGuard (h : |y-camp e| ≤ 37*broad e) (cap : t ≤ e.stop) : Fourteen.guard e.j.M e.j.h y t true :=
  dayGuard e.waiting.1 (stationInner h) ((cap.trans e.time).trans le_self_add)

/-- No arm and no member. -/
theorem stationMild (seed : Seeded) (h : |y-camp e| ≤ 37*broad e) (cap : t ≤ e.stop) : ¬Kind.solid (e.j.data y t).kind := by
  intro solid
  have space : coreGuard (installed g).plan e.j.n e.x y := (stationNear h).trans (by have := unitBig e; omega)
  exact solid.2 (noMembers seed g e y space t cap solid.1)

theorem stationOrigin (h : |y-camp e| ≤ 36*broad e) :
    originColor (shown (installed g).orbit) e.j.w e.j.n e.j.trial.msg y
      (SelfOrg.start (installed g).plan e.j.n) (3*big (installed g).plan e.j.n) := campOrigin h

/-- At the start and before. -/
theorem stationFirst (seed : Seeded) (h : |y-camp e| ≤ 36*broad e) (early : t ≤ SelfOrg.start (installed g).plan e.j.n)
    (on : e.j.present y t) : e.j.hue (e.j.h y t) = e.j.trial.msg 0 := by
  have slack := Cradle.Corridor.width e.j
  have w := unitBig e
  refine Cradle.Corridor.ink e.j e.waiting.1 (fun u near => stationOrigin h u (near.trans ?_)) (Assembly.receiver.large g) (seed g e.j)
    ((stationNear (h.trans ?_)).trans ?_) (early.trans le_self_add) (early.trans le_self_add) on
  · omega
  · change _ ≤ 37*big (installed g).plan e.j.n; change 36*big (installed g).plan e.j.n ≤ _; omega
  · omega

/-- A cell stands near every place. -/
theorem stationCover (seed : Seeded) (h : |y-camp e| ≤ 36*broad e) (after : (SelfOrg.start (installed g).plan e.j.n:Time) ≤ t)
    (cap : t ≤ e.stop) : ∃ z, |z-y| < 3*(e.j.s.B:ℤ) ∧ e.j.present z t := by
  have w := unitBig e
  have blue := stationOrigin h y (by rw [sub_self,abs_zero]; omega)
  have safe : SelfOrg.safe e.j.w e.j.n y (SelfOrg.start (installed g).plan e.j.n) t (9*B (installed g).plan.R e.j.n) := by
    intro z dist v high _
    change |z-y| ≤ 9*(e.j.s.B:ℤ) at dist
    have near : |z-camp e| ≤ 37*broad e := by
      change |y-camp e| ≤ 36*big (installed g).plan e.j.n at h
      change _ ≤ 37*big (installed g).plan e.j.n
      rw [abs_le] at *
      omega
    obtain ⟨l,r⟩ := inner.wide (stationInner near) z (Ten.center_in e.j.M.width z true)
    refine e.waiting.1.clean z l r v (high.trans ((add_le_add_left (cap.trans e.time) _).trans ?_)) ?_
    · exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 6) zero_le) _).trans (reserveSpan _ _ le_rfl)
    exact (show (endDate (installed g).plan e.j.n:Time) < Ysize (installed g).plan e.j.n*(Eleven.upper (installed g).plan.R e.j.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero (installed g).plan e.j.n).trans_le le_add_self
  have stays := SelfOrg.persistent e.j.w e.j.n (installed g).orbit e.j.ok.1 (Cradle.Corridor.cover e.j (seed g e.j)).1 after safe
    (SelfOrg.controlled _ _ _ _ blue)
  obtain ⟨z,d,close,seen⟩ := stays.1
  exact ⟨z,close,(e.j.display.mp seen).1⟩

theorem stationClosed (seed : Seeded) (h : |y-camp e| ≤ 36*broad e) (after : (SelfOrg.start (installed g).plan e.j.n:Time) < u)
    (cap : u ≤ e.stop) : ¬Ten.isolatedBefore e.j.M.L e.j.M.B e.j.h y u := by
  rintro ⟨r,ru,alone⟩
  obtain ⟨t,low,tu⟩ := exists_between (max_lt ru after)
  obtain ⟨z,close,on⟩ := stationCover seed h ((le_max_right _ _).trans low.le) (tu.le.trans cap)
  have cut := alone t ((le_max_left _ _).trans_lt low) tu z on
  have pos : 0 < (e.j.M.B:ℤ) := by exact_mod_cast e.j.M.width
  change |z-y| < 3*(e.j.M.B:ℤ) at close
  rw [abs_lt] at close
  have here : max z (y-2*(e.j.M.B:ℤ)) ∈ Set.Ico (y-2*(e.j.M.B:ℤ)) (y+3*(e.j.M.B:ℤ)) := ⟨by omega,by omega⟩
  have body : max z (y-2*(e.j.M.B:ℤ)) ∈ Set.Ico z (z+(e.j.M.B:ℤ)) := ⟨by omega,by omega⟩
  exact Set.disjoint_left.mp cut here body

/-- The front loses at most one cell where no arm and no member stands. -/
theorem one_loss {p : Design} {δ : ℝ} {r : Stage p δ} {σ : ℤ} {J M : Bool} {lo hi lo' hi' : ℤ} {n : ℕ} {T : ℕ → Time}
    (V : HueFilm.Run r σ J M lo hi lo' hi' n T) {m k : ℕ} {a e : ℤ} {q c : ℕ → ℤ} (X : V.film.Front m k a e q c) (kn : k ≤ n)
    (la : lo'+r.M.B ≤ a) (eh : e+8*r.M.B ≤ hi') (mild : ∀ x w, w ≤ T n → (∃ l, m ≤ l ∧ l ≤ k ∧ (σ*x = c l ∨ σ*x = c l+r.M.B)) →
      ¬Kind.solid (r.data x w).kind) : losses V.film c m k ≤ 1 := by
  suffices ∀ i, m ≤ i → i ≤ k → losses V.film c m i ≤ 1 from this k X.le le_rfl
  intro i mi
  induction i, mi using Nat.le_induction with
  | base => intro _; simp [losses]
  | succ i mi ih =>
    intro ik
    have := ih (by omega)
    rw [losses_succ mi]
    by_cases good : V.film.good (i+1) (c i)
    · simp only [good,ite_true]; omega
    simp only [good,ite_false]
    by_contra no
    obtain ⟨l,ml,lk,_,x,w,_,wl,solid,_,_,_,at'⟩ := V.hook X kn la eh mi (by omega) good (by omega)
    exact mild x w (wl.trans (V.reel.mono (lk.trans kn) le_rfl)) ⟨l,ml,lk,at'⟩ solid

/-- The padding of the clean interval. -/
abbrev rim (e : Round g) : ℤ := 100*(e.j.s.B:ℤ)

/-- No cell of the other color comes into the middle from the side σ. The left end of the interval in this view is E. -/
theorem noCreep (seed : Seeded) (up : e.j.s.n ≠ 0) (tu : (SelfOrg.start (installed g).plan e.j.n:Time) < u) (ut : u ≤ e.stop)
    {σ E : ℤ} {J : Bool} (sign : (σ = 1 ∧ J = true ∧ E = camp e-36*broad e) ∨
      (σ = -1 ∧ J = false ∧ E = -(camp e+36*broad e)))
    (clean : ∀ z, E+rim e ≤ σ*z → σ*z ≤ E+72*broad e-rim e → ∀ s, (SelfOrg.start (installed g).plan e.j.n:Time) ≤ s → s < u →
      ¬Tinted e.j (!e.j.trial.msg 0) z s)
    {z : ℤ} (lo₀ : E+rim e ≤ σ*z) (hi₀ : σ*z < E+rim e+e.j.s.B) (bad : Tinted e.j (!e.j.trial.msg 0) z u) : False := by
  obtain ⟨w0,wide⟩ := unitBig e
  change 400000000*(e.j.s.B:ℤ) ≤ broad e at wide
  obtain ⟨n,T,T0,Tn,L⟩ := reel_exists e.j (camp e-36*broad e) (camp e+36*broad e) tu.le
  have mb : (e.j.M.B:ℤ) = e.j.s.B := rfl
  have pm : σ = 1 ∨ σ = -1 := sign.imp (·.1) (·.1)
  have inside (x : ℤ) (h1 : E ≤ σ*x) (h2 : σ*x ≤ E+72*broad e) : |x-camp e| ≤ 36*broad e := by
    rw [abs_le]
    rcases sign with ⟨h,_,e⟩|⟨h,_,e⟩ <;> rw [h,e] at h1 h2 <;> constructor <;> omega
  have view (x : ℤ) (h1 : E+8*e.j.s.B ≤ x) (h2 : x ≤ E+rim e+8*e.j.s.B) (y : ℤ) (hy : |y-σ*x| ≤ 8*(e.j.s.B:ℤ)) :
      |y-camp e| ≤ 36*broad e := by
    unfold rim at h2
    rw [abs_le] at hy
    refine inside y ?_ ?_ <;> rcases pm with h|h <;> rw [h] at hy ⊢ <;> omega
  have more {y : ℤ} (h : |y-camp e| ≤ 36*broad e) : |y-camp e| ≤ 37*broad e := h.trans (by omega)
  have H8 := lateStart up
  have V : HueFilm.Run e.j σ J (e.j.trial.msg 0) (camp e-36*broad e) (camp e+36*broad e) (E+8*e.j.s.B) (E+rim e+8*e.j.s.B) n T := by
    refine ⟨sign.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩),L,up,?_,seed g e.j,Gap15.affordable (s:=e.j.s) (huge g),?_,?_,?_,?_⟩
    · rw [T0]
      exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans H8
    · intro x h1 h2
      rw [mb]
      have p1 := abs_le.mp (view x h1 h2 (σ*x-8*e.j.s.B) (by rw [abs_le]; constructor <;> omega))
      have p2 := abs_le.mp (view x h1 h2 (σ*x+8*e.j.s.B) (by rw [abs_le]; constructor <;> omega))
      constructor <;> omega
    · intro x h1 h2 y hy s hs
      rw [Tn] at hs
      exact stationGuard (more (view x h1 h2 y hy)) (hs.trans ut)
    · intro x h1 h2 s s1 s2 _
      rw [T0] at s1
      rw [Tn] at s2
      exact stationClosed seed (view x h1 h2 (σ*x) (by simp [w0.le])) s1 (s2.trans ut)
    intro x h1 h2 y hy s hs _
    rw [Tn] at hs
    exact stationMild seed (more (view x h1 h2 y hy)) (hs.trans ut)
  have hue (d : Bool) : d = e.j.trial.msg 0 ∨ d = !e.j.trial.msg 0 := by cases d <;> cases e.j.trial.msg 0 <;> simp
  have either {x : ℤ} {i : ℕ} (on : e.j.present x (T i)) : V.film.bad i (σ*x) ∨ V.film.good i (σ*x) := by
    change Tinted e.j _ (σ*(σ*x)) _ ∨ Tinted e.j _ (σ*(σ*x)) _
    rw [flip pm]
    exact (hue (e.j.hue (e.j.h x (T i)))).symm.imp (fun h => ⟨on,h⟩) (fun h => ⟨on,h⟩)
  have cover (i : ℕ) (hin : i ≤ n) (x : ℤ) (h1 : E ≤ x) (h2 : x ≤ E+72*broad e) :
      ∃ y, x-3*e.j.s.B < y ∧ y < x+3*e.j.s.B ∧ (V.film.bad i y ∨ V.film.good i y) := by
    have a1 := inside (σ*x) (by rwa [flip pm]) (by rwa [flip pm])
    have t1 := L.mono (Nat.zero_le i) hin
    have t2 := L.mono hin le_rfl
    rw [T0] at t1
    rw [Tn] at t2
    obtain ⟨y,hy,on⟩ := stationCover seed a1 t1 (t2.trans ut)
    rw [abs_lt] at hy
    refine ⟨σ*y,?_,?_,either on⟩ <;> rcases pm with h|h <;> rw [h] at hy ⊢ <;> omega
  have mid (i : ℕ) (hin : i < n) (x : ℤ) (h1 : E+rim e ≤ x) (h2 : x ≤ E+72*broad e-rim e) : ¬V.film.bad i x := by
    have t1 := L.mono (Nat.zero_le i) hin.le
    have t2 := L.strict hin le_rfl
    rw [T0] at t1
    rw [Tn] at t2
    exact clean (σ*x) (by rwa [flip pm]) (by rwa [flip pm]) _ t1 t2
  have n0 : 0 < n := by
    by_contra no
    obtain rfl : n = 0 := by omega
    rw [T0] at Tn
    exact tu.ne Tn
  have none (x : ℤ) (h1 : E+9*e.j.s.B ≤ x) (h2 : x < E+rim e+8*e.j.s.B) : ¬V.film.bad 0 x := by
    intro h
    have h : Tinted e.j (!e.j.trial.msg 0) (σ*x) (T 0) := h
    rw [T0] at h
    unfold rim at h2
    have a1 := inside (σ*x) (by rw [flip pm]; omega) (by rw [flip pm]; omega)
    have := (stationFirst seed a1 le_rfl h.1).symm.trans h.2
    cases h' : e.j.trial.msg 0 <;> rw [h'] at this <;> exact Bool.noConfusion this
  have last : V.film.bad n (σ*z) := by
    change Tinted e.j _ (σ*(σ*z)) _
    rw [flip pm,Tn]; exact bad
  have edge (x : ℤ) (h1 : E+rim e ≤ x) (h2 : x < E+rim e+8*e.j.s.B) (h : V.film.bad n x) : x < E+rim e+e.j.s.B := by
    unfold rim at h1 h2 ⊢
    have h' : V.film.bad (n-1+1) x := by rwa [show n-1+1 = n by omega]
    rcases V.film.badBorn (n-1) (by omega) x (show E+8*e.j.s.B ≤ x by omega) (show x ≤ E+rim e+8*e.j.s.B by unfold rim; omega) h' with k|⟨y,e',k,_⟩
    · exact absurd k (mid (n-1) (by omega) x (by unfold rim; omega) (by unfold rim; omega))
    by_contra no
    rw [mb] at e'
    exact mid (n-1) (by omega) y (by unfold rim; rcases e' with e'|e' <;> omega) (by unfold rim; rcases e' with e'|e' <;> omega) k
  have gap (i : ℕ) (hin : i ≤ n) (q c : ℤ) (h1 : E+9*e.j.s.B ≤ q) (h2 : q < E+rim e+e.j.s.B) (P : V.film.Pair i q c) :
      c < q+6*e.j.s.B := by
    unfold rim at h2
    obtain ⟨y,y1,y2,k⟩ := cover i hin (q+3*e.j.s.B) (by omega) (by omega)
    by_contra no
    have := P.clear y (by omega) (by omega)
    exact k.elim this.1 this.2
  obtain ⟨y,y1,y2,k⟩ := cover n le_rfl (σ*z+3*e.j.s.B) (by unfold rim at *; omega) (by unfold rim at *; omega)
  have good : V.film.good n y := by
    refine k.resolve_left fun h => ?_
    have r := edge y (by omega) (by omega) h
    have := V.film.legal n le_rfl _ _ (.inl last) (.inl h) (by omega)
    rw [mb] at this
    omega
  obtain ⟨q₀,c₀,p1,p2,P,_⟩ := Films.first (F:=V.film) le_rfl last good (by omega)
  have pl := P.lt
  have q1 := edge q₀ (by omega) (by omega) P.bad
  obtain ⟨m,q,c,X,eq,ec⟩ := Films.front (F:=V.film) (a:=E+9*e.j.s.B) (e:=E+rim e) (by unfold rim; omega)
    (show E+8*e.j.s.B ≤ _ by omega) (show E+rim e+8*e.j.M.B ≤ E+rim e+8*e.j.s.B from le_rfl) none
    (fun i hin q c h1 h2 P => gap i hin q c h1 h2 P)
    (fun i hin x h1 h2 h => by
      by_contra no
      change x < E+rim e+8*e.j.s.B at h2
      exact mid i hin x (by omega) (by unfold rim at *; omega) h) n q₀ c₀ le_rfl P q1 (show c₀ < E+rim e+8*e.j.s.B by omega)
  have count := one_loss V X le_rfl (by rw [mb]; omega) (by rw [mb]) (by
    rintro x v vn ⟨l,ml,lk,at'⟩
    rw [Tn] at vn
    have cap := X.cap l ml lk
    have pr := (X.pair l ml lk).lt
    have low : E+7*e.j.s.B ≤ c l := by
      by_contra no
      have := V.film.legal l lk _ _ (.inl (X.pair l ml lk).bad) (.inr (X.pair l ml lk).good) pr
      rcases ml.eq_or_lt with h|h
      · subst h
        by_cases mk : m < n
        · have k1 := (X.link m le_rfl mk).low
          have k2 := X.floor (m+1) (by omega) (by omega)
          rw [mb] at k1; omega
        have : m = n := le_antisymm lk (not_lt.mp mk)
        rw [this] at no
        unfold rim at lo₀
        omega
      have := X.floor l h lk
      omega
    rw [mb] at cap at'
    unfold rim at cap
    refine stationMild seed (more (inside x ?_ ?_)) (vn.trans ut) <;> omega)
  have mk : m < n := X.le.lt_of_ne fun h => by
    have := X.start
    unfold rim at lo₀
    rw [h] at this
    omega
  have rise := X.rise n X.le le_rfl
  have l1 := (X.link m le_rfl mk).low
  have l2 := (X.link m le_rfl mk).top
  have g' := X.gap (m+1) (by omega) mk
  have s := X.start
  generalize losses V.film c m n = z' at rise count
  rw [mb] at rise l1 l2 g'
  have : (z':ℤ) ≤ 1 := by exact_mod_cast count
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 6*(e.j.s.B:ℤ) by omega)
  unfold rim at lo₀
  rw [ec] at rise
  omega

/-- **One color.** Within nine colonies of the station all cells show the message color as long as the target waits. -/
theorem stationTint (seed : Seeded) (h : |z-camp e| ≤ 35*broad e) (cap : t ≤ e.stop) (on : e.j.present z t) :
    (e.j.data z t).core.val.color = e.j.trial.msg 0 := by
  change e.j.hue (e.j.h z t) = _
  obtain ⟨w0,wide⟩ := unitBig e
  change 400000000*(e.j.s.B:ℤ) ≤ broad e at wide
  rcases le_total t (SelfOrg.start (installed g).plan e.j.n) with early|late
  · exact stationFirst seed (h.trans (by omega)) early on
  have start {y : ℤ} (hy : |y-camp e| ≤ 36*broad e) : ¬Tinted e.j (!e.j.trial.msg 0) y (SelfOrg.start (installed g).plan e.j.n) := by
    intro h
    have := (stationFirst seed hy le_rfl h.1).symm.trans h.2
    cases h' : e.j.trial.msg 0 <;> rw [h'] at this <;> exact Bool.noConfusion this
  by_contra ne
  have bad : Tinted e.j (!e.j.trial.msg 0) z t := by
    refine ⟨on,?_⟩
    revert ne
    cases e.j.hue (e.j.h z t) <;> cases e.j.trial.msg 0 <;> simp
  by_cases up : e.j.s.n = 0
  · have low : e.j.n = 0 := up
    have near {y : ℤ} (hy : |y-z| ≤ 2*(e.j.M.B:ℤ)) : |y-camp e| ≤ 37*broad e := by
      change |y-z| ≤ 2*(e.j.s.B:ℤ) at hy
      rw [abs_le] at *; omega
    have safe : ∀ y, |y-z| ≤ 2*(e.j.M.B:ℤ) → ∀ q ≤ t, Fourteen.guard e.j.M e.j.h y q true := fun y hy q qt => stationGuard (near hy) (qt.trans cap)
    have old := WorkBand.Cycle.Shelter.Duet.FirstInk.low_present e.j low (safe z (by simp) _ late)
    exact ne (WorkBand.Cycle.Shelter.Duet.FirstInk.low_keeps e.j low (seed g e.j) late safe (stationFirst seed (h.trans (by omega)) le_rfl old)
      fun q qt hard => (stationMild seed (near (by simp)) (qt.trans cap) hard).elim)
  obtain ⟨x,hx,u,tu,uv,here,past⟩ := first_bad e.j.ground.regular.right
    (Set.finite_Icc (camp e-36*broad e+rim e) (camp e+36*broad e-rim e))
    (fun _ s => e.j.M.L.present s ∧ e.j.hue s = !e.j.trial.msg 0) (y:=z) (by unfold rim; rw [abs_le] at h; constructor <;> omega) late
    (fun y hy k => start (by have h1 := hy.1; have h2 := hy.2; unfold rim at h1 h2; rw [abs_le]; constructor <;> omega) k) bad
  have ut := uv.trans cap
  have hx1 := hx.1
  have hx2 := hx.2
  unfold rim at hx1 hx2
  have clean (y : ℤ) (h1 : camp e-36*broad e+rim e ≤ y) (h2 : y ≤ camp e+36*broad e-rim e) (s : Time)
      (ts : (SelfOrg.start (installed g).plan e.j.n:Time) ≤ s) (su : s < u) : ¬Tinted e.j (!e.j.trial.msg 0) y s := past y ⟨h1,h2⟩ s ts su
  obtain ⟨n,T,T0,Tn,L⟩ := reel_exists e.j (camp e-36*broad e) (camp e+36*broad e) tu.le
  have n0 : 0 < n := by
    by_contra no
    obtain rfl : n = 0 := by omega
    rw [T0] at Tn
    exact tu.ne Tn
  have sn : n-1+1 = n := by omega
  have d1 : (SelfOrg.start (installed g).plan e.j.n:Time) ≤ T (n-1) := by have := L.mono (Nat.zero_le (n-1)) (by omega); rwa [T0] at this
  have d2 : T (n-1) < u := by have := L.lt (n-1) (by omega); rwa [sn,Tn] at this
  have mb : (e.j.M.B:ℤ) = e.j.s.B := rfl
  have born := L.born (i:=n-1) (x:=x) (d:=!e.j.trial.msg 0) up
    (by rw [T0]; exact (le_mul_of_one_le_left zero_le (by norm_num)).trans (lateStart up))
    (by rw [mb]; omega) (by rw [mb]; omega) (by omega)
    (fun y hy s hs => by
      rw [sn,Tn] at hs
      rw [mb,abs_le] at hy
      exact stationGuard (by rw [abs_le]; constructor <;> omega) (hs.trans ut))
    (fun _ => by rw [sn,Tn]; exact stationClosed seed (by rw [abs_le]; constructor <;> omega) tu ut)
    (by rw [sn,Tn]; exact here)
  rcases born with k|⟨_,_,y,near,k,_⟩
  · exact clean x hx.1 hx.2 _ d1 d2 k
  rw [mb] at near
  have out : y < camp e-36*broad e+rim e ∨ camp e+36*broad e-rim e < y := by
    by_contra! no
    exact clean y no.1 no.2 _ d1 d2 k
  unfold rim at out
  rcases out with o|o
  · refine noCreep seed up tu ut (σ:=1) (E:=camp e-36*broad e) (J:=true) (.inl ⟨rfl,rfl,rfl⟩) (fun z h1 h2 => ?_) (z:=x) ?_ ?_ here
    · rw [one_mul] at h1 h2
      exact clean z h1 (by linarith)
    · rw [one_mul]; exact hx.1
    unfold rim; omega
  refine noCreep seed up tu ut (σ:=-1) (E:=-(camp e+36*broad e)) (J:=false) (.inr ⟨rfl,rfl,rfl⟩) (fun z h1 h2 => ?_) (z:=x) ?_ ?_ here
  · exact clean z (by linarith) (by linarith)
  · unfold rim; omega
  unfold rim; omega

/-- The ground of a contest near the station. -/
theorem stationDyed (seed : Seeded) (h : |z-camp e| ≤ 34*broad e) : Dyed e z e.stop where
  cap := le_rfl
  safe := stationNear (h.trans (by have := unitBig e; change _ ≤ 37*big (installed g).plan e.j.n; change 34*big (installed g).plan e.j.n ≤ _; omega))
  hue := fun x y hx hy s hs t ht on on' => by
    obtain ⟨w0,wide⟩ := unitBig e
    change 400000000*(e.j.s.B:ℤ) ≤ broad e at wide
    have near {x : ℤ} (hx : |x-z| ≤ 6*(e.j.s.B:ℤ)) : |x-camp e| ≤ 35*broad e := by rw [abs_le] at *; omega
    rw [stationTint seed (near hx) hs on,stationTint seed (near hy) ht on']

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.stationDyed
