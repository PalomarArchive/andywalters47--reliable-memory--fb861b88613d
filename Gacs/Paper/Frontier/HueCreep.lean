module

public import Gacs.Paper.Frontier.HueCount
public import Gacs.Paper.Frontier.HueBottom

/-! §21.12. The sweep statement at every level. A first cell of the other color in the middle has its parent at one of the two edges. Seen from
that side there is a front, which came from the end of the interval, and in one sweep it cannot come so far. -/

@[expose] public section

namespace Gacs.Paper.Frontier.HueFilm
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus Cradle.Splice Control FirstHue
open scoped Classical ENNReal Control
open Nineteen Twenty Lift21 SelfOrg WorkBand.Cycle.Shelter.Duet.FirstInk Cradle Cradle.Glass
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {g : Goal} {R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val}

theorem not_isolated_wide (init : (lower R).startBirth) {l h y : ℤ} {u : Time} (strip : StartStrip R l h)
    (near : |y-R.x| ≤ 5370*Lift21.big (Assembly.receiver.design g).plan R.n) (off : y+((lower R).s.B:ℤ) ≤ l ∨ h ≤ y)
    (after : (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) < u) (date : byStart R u) :
    ¬Ten.isolatedBefore (lower R).M.L (lower R).M.B (lower R).h y u := by
  rintro ⟨r,ru,alone⟩
  obtain ⟨t,low,tu⟩ := exists_between (max_lt ru after)
  obtain ⟨z,close,on⟩ := coveredWide R init strip near off ((le_max_right _ _).trans low.le) (tu.le.trans date)
  have cut := alone t ((le_max_left _ _).trans_lt low) tu z on
  have pos : 0 < ((lower R).M.B:ℤ) := by exact_mod_cast (lower R).M.width
  change |z-y| < 3*((lower R).M.B:ℤ) at close
  rw [abs_lt] at close
  have here : max z (y-2*((lower R).M.B:ℤ)) ∈ Set.Ico (y-2*((lower R).M.B:ℤ)) (y+3*((lower R).M.B:ℤ)) := ⟨by omega,by omega⟩
  have body : max z (y-2*((lower R).M.B:ℤ)) ∈ Set.Ico z (z+((lower R).M.B:ℤ)) := ⟨by omega,by omega⟩
  exact Set.disjoint_left.mp cut here body

/-- The place of the clean interval, and what is known about it up to the date T'. -/
structure Field (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val) (a b : ℤ) (t t' : Time) : Prop where
  big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R
  init : (lower R).startBirth
  up : (lower R).s.n ≠ 0
  start : (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) ≤ t
  span : t' ≤ t+((lower R).s.Q:Time)*(lower R).s.high
  date : byStart R t'
  place : ∀ z, a ≤ z → z ≤ b → |z-R.x| ≤ 5340*Lift21.big (Assembly.receiver.design g).plan R.n
  covered : ∀ z, a ≤ z → z ≤ b → ∀ u, t ≤ u → u ≤ t' → ∃ y, |y-z| < 3*((lower R).s.B:ℤ) ∧ (lower R).present y u
  open' : ∀ z, a ≤ z → z ≤ b → ∀ u, t < u → u ≤ t' → ¬Ten.isolatedBefore (lower R).M.L (lower R).M.B (lower R).h z u
  tame : ∀ z, a ≤ z → z ≤ b → ∀ u ≤ t', ¬Wrong R z u
  wide : 2^50*((lower R).s.B:ℤ) ≤ b-a
  room : 2^50*((lower R).s.B:ℤ) ≤ ((lower R).s.Q:ℤ)*(lower R).s.B
  pure : Pure R a b t

/-- The padding of one sweep. -/
abbrev pad (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val) : ℤ := 2^40*((lower R).s.B:ℤ)

/-- No cell of the other color comes into the middle from the side σ. The left end of the interval in this view is E. -/
theorem no_creep {a b : ℤ} {t t' : Time} (F : Field R a b t t') {u : Time} (tu : t < u) (ut : u ≤ t')
    {σ E : ℤ} {J : Bool} (sign : (σ = 1 ∧ J = true ∧ E = a) ∨ (σ = -1 ∧ J = false ∧ E = -b))
    (clean : ∀ z, E+pad R ≤ σ*z → σ*z ≤ E+(b-a)-pad R → ∀ s, t ≤ s → s < u → ¬Tinted (lower R) (!R.m.msg 0) z s)
    {z : ℤ} (lo₀ : E+pad R ≤ σ*z) (hi₀ : σ*z < E+pad R+(lower R).s.B) (bad : Tinted (lower R) (!R.m.msg 0) z u) : False := by
  obtain ⟨n,T,T0,Tn,L⟩ := reel_exists (lower R) a b tu.le
  have w0 : (0:ℤ) < (lower R).s.B := by exact_mod_cast (limits (lower R).s).2.1
  have mb : ((lower R).M.B:ℤ) = (lower R).s.B := rfl
  have wide := F.wide
  have room := F.room
  have pm : σ = 1 ∨ σ = -1 := sign.imp (·.1) (·.1)
  have big0 : (0:ℤ) < Lift21.big (Assembly.receiver.design g).plan R.n := by exact_mod_cast (limits (lower R).s.next).2.1
  have inside (x : ℤ) (h1 : E ≤ σ*x) (h2 : σ*x ≤ E+(b-a)) : a ≤ x ∧ x ≤ b := by
    rcases sign with ⟨h,_,e⟩|⟨h,_,e⟩ <;> rw [h,e] at h1 h2 <;> constructor <;> omega
  -- the window
  have view (x : ℤ) (h1 : E+8*(lower R).s.B ≤ x) (h2 : x ≤ E+pad R+8*(lower R).s.B) (y : ℤ) (hy : |y-σ*x| ≤ 8*((lower R).s.B:ℤ)) :
      a ≤ y ∧ y ≤ b := by
    unfold pad at h2
    rw [abs_le] at hy
    refine inside y ?_ ?_ <;> rcases pm with h|h <;> rw [h] at hy ⊢ <;> omega
  have start : (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) ≤ t := F.start
  have H8 : 8*(lower R).s.high ≤ t := (start_late R F.up).trans start
  have V : Run (lower R) σ J (R.m.msg 0) a b (E+8*(lower R).s.B) (E+pad R+8*(lower R).s.B) n T := by
    refine ⟨sign.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩),L,F.up,?_,F.init,WorkBand.Cycle.Shelter.Duet.Ridge.Sprout.funds _,?_,?_,?_,?_⟩
    · rw [T0]
      exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans H8
    · intro x h1 h2
      rw [mb]
      exact ⟨(view x h1 h2 (σ*x-8*(lower R).s.B) (by rw [abs_le]; constructor <;> omega)).1,
        (view x h1 h2 (σ*x+8*(lower R).s.B) (by rw [abs_le]; constructor <;> omega)).2⟩
    · intro x h1 h2 y hy s hs
      rw [Tn] at hs
      obtain ⟨y1,y2⟩ := view x h1 h2 y hy
      exact strip_guard R ((F.place y y1 y2).trans (by omega)) (ut.trans F.date) s hs
    · intro x h1 h2 s s1 s2 _
      rw [T0] at s1
      rw [Tn] at s2
      obtain ⟨y1,y2⟩ := view x h1 h2 (σ*x) (by simp [w0.le])
      exact F.open' _ y1 y2 s s1 (s2.trans ut)
    intro x h1 h2 y hy s hs ne solid
    rw [Tn] at hs
    obtain ⟨y1,y2⟩ := view x h1 h2 y hy
    exact F.tame y y1 y2 s (hs.trans ut) ⟨solid,ne⟩
  have hue (d : Bool) : d = R.m.msg 0 ∨ d = !R.m.msg 0 := by cases d <;> cases R.m.msg 0 <;> simp
  have either {x : ℤ} {i : ℕ} (on : (lower R).present x (T i)) : V.film.bad i (σ*x) ∨ V.film.good i (σ*x) := by
    change Tinted (lower R) _ (σ*(σ*x)) _ ∨ Tinted (lower R) _ (σ*(σ*x)) _
    rw [flip pm]
    exact (hue ((lower R).hue ((lower R).h x (T i)))).symm.imp (fun h => ⟨on,h⟩) (fun h => ⟨on,h⟩)
  have cover (i : ℕ) (hin : i ≤ n) (x : ℤ) (h1 : E ≤ x) (h2 : x ≤ E+(b-a)) :
      ∃ y, x-3*(lower R).s.B < y ∧ y < x+3*(lower R).s.B ∧ (V.film.bad i y ∨ V.film.good i y) := by
    obtain ⟨a1,a2⟩ := inside (σ*x) (by rwa [flip pm]) (by rwa [flip pm])
    have t1 := L.mono (Nat.zero_le i) hin
    have t2 := L.mono hin le_rfl
    rw [T0] at t1
    rw [Tn] at t2
    obtain ⟨y,hy,on⟩ := F.covered _ a1 a2 (T i) t1 (t2.trans ut)
    rw [abs_lt] at hy
    refine ⟨σ*y,?_,?_,either on⟩ <;> rcases pm with h|h <;> rw [h] at hy ⊢ <;> omega
  -- the middle is clean before u
  have mid (i : ℕ) (hin : i < n) (x : ℤ) (h1 : E+pad R ≤ x) (h2 : x ≤ E+(b-a)-pad R) : ¬V.film.bad i x := by
    have t1 := L.mono (Nat.zero_le i) hin.le
    have t2 := L.strict hin le_rfl
    rw [T0] at t1
    rw [Tn] at t2
    exact clean _ (by rwa [flip pm]) (by rwa [flip pm]) _ t1 t2
  have n0 : 0 < n := by
    by_contra no
    obtain rfl : n = 0 := by omega
    rw [T0] at Tn
    exact tu.ne Tn
  have none (x : ℤ) (h1 : E+9*(lower R).s.B ≤ x) (h2 : x < E+pad R+8*(lower R).s.B) : ¬V.film.bad 0 x := by
    intro h
    have h : Tinted (lower R) (!R.m.msg 0) (σ*x) (T 0) := h
    rw [T0] at h
    unfold pad at h2
    obtain ⟨a1,a2⟩ := inside (σ*x) (by rw [flip pm]; omega) (by rw [flip pm]; omega)
    have := (F.pure _ ⟨a1,a2⟩ t le_rfl h.1).symm.trans h.2
    cases h' : R.m.msg 0 <;> rw [h'] at this <;> exact Bool.noConfusion this
  have last : V.film.bad n (σ*z) := by
    change Tinted (lower R) _ (σ*(σ*z)) _
    rw [flip pm,Tn]; exact bad
  -- at the last date a bad cell of the middle lies at its rim
  have rim (x : ℤ) (h1 : E+pad R ≤ x) (h2 : x < E+pad R+8*(lower R).s.B) (h : V.film.bad n x) : x < E+pad R+(lower R).s.B := by
    unfold pad at h1 h2 ⊢
    have h' : V.film.bad (n-1+1) x := by rwa [show n-1+1 = n by omega]
    rcases V.film.badBorn (n-1) (by omega) x (show E+8*(lower R).s.B ≤ x by omega) (show x ≤ E+pad R+8*(lower R).s.B by unfold pad; omega) h' with k|⟨y,e,k,_⟩
    · exact absurd k (mid (n-1) (by omega) x (by unfold pad; omega) (by unfold pad; omega))
    by_contra no
    rw [mb] at e
    exact mid (n-1) (by omega) y (by unfold pad; rcases e with e|e <;> omega) (by unfold pad; rcases e with e|e <;> omega) k
  have gap (i : ℕ) (hin : i ≤ n) (q c : ℤ) (h1 : E+9*(lower R).s.B ≤ q) (h2 : q < E+pad R+(lower R).s.B) (P : V.film.Pair i q c) :
      c < q+6*(lower R).s.B := by
    unfold pad at h2
    obtain ⟨y,y1,y2,k⟩ := cover i hin (q+3*(lower R).s.B) (by omega) (by omega)
    by_contra no
    have := P.clear y (by omega) (by omega)
    exact k.elim this.1 this.2
  obtain ⟨y,y1,y2,k⟩ := cover n le_rfl (σ*z+3*(lower R).s.B) (by unfold pad at *; omega) (by unfold pad at *; omega)
  have good : V.film.good n y := by
    refine k.resolve_left fun h => ?_
    have r := rim y (by omega) (by omega) h
    have := V.film.legal n le_rfl _ _ (.inl last) (.inl h) (by omega)
    rw [mb] at this
    omega
  obtain ⟨q₀,c₀,p1,p2,P,_⟩ := Films.first (F:=V.film) le_rfl last good (by omega)
  have pl := P.lt
  have q1 := rim q₀ (by omega) (by omega) P.bad
  obtain ⟨m,q,c,X,eq,ec⟩ := Films.front (F:=V.film) (a:=E+9*(lower R).s.B) (e:=E+pad R) (by unfold pad; omega)
    (show E+8*(lower R).s.B ≤ _ by omega) (show E+pad R+8*(lower R).M.B ≤ E+pad R+8*(lower R).s.B from le_rfl) none
    (fun i hin q c h1 h2 P => gap i hin q c h1 h2 P)
    (fun i hin x h1 h2 h => by
      by_contra no
      change x < E+pad R+8*(lower R).s.B at h2
      exact mid i hin x (by omega) (by unfold pad at *; omega) h) n q₀ c₀ le_rfl P q1 (show c₀ < E+pad R+8*(lower R).s.B by omega)
  have H0 : (0:ℝ) < ((lower R).s.high:ℝ) := by exact_mod_cast V.pos
  have short := front_short V X le_rfl (by rw [mb]; omega) (by rw [mb]) F.big (t:=t-(lower R).s.high)
    (fun w hw => by
      rw [T0] at hw
      exact tsub_le_iff_right.mpr hw.le)
    (by
      rw [Tn]
      have cut : t-(lower R).s.high+(lower R).s.high = t := tsub_add_cancel_of_le ((le_mul_of_one_le_left zero_le (by norm_num)).trans H8)
      have one : (lower R).s.high ≤ ((lower R).s.Q:Time)*(lower R).s.high :=
        le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ (lower R).s.Q by have := reach_modulus (lower R).s; omega))
      refine (ut.trans F.span).trans ?_
      calc
        t+((lower R).s.Q:Time)*(lower R).s.high = (t-(lower R).s.high)+((lower R).s.high+((lower R).s.Q:Time)*(lower R).s.high) := by
          rw [←add_assoc,cut]
        _ ≤ _ := by rw [two_mul]; exact add_le_add_right (add_le_add_left one _) _)
    (by rw [Tn]; exact ut.trans F.date)
    (fun x h1 h2 => by
      obtain ⟨a1,a2⟩ := view x h1 h2 (σ*x) (by simp [w0.le])
      exact F.place _ a1 a2)
    (by unfold pad; omega) (by rw [eq]; unfold pad at *; omega)
  rw [ec] at short
  unfold pad at *
  omega

/-- Nothing of the other color comes into the middle in one sweep. -/
theorem Field.middle {a b : ℤ} {t t' : Time} (F : Field R a b t t') {z : ℤ} (h1 : a+pad R ≤ z) (h2 : z ≤ b-pad R)
    {v : Time} (tv : t ≤ v) (vt : v ≤ t') : ¬Tinted (lower R) (!R.m.msg 0) z v := by
  intro bad
  have w0 : (0:ℤ) < (lower R).s.B := by exact_mod_cast (limits (lower R).s).2.1
  have wide := F.wide
  have start : (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) ≤ t := F.start
  have big0 : (0:ℤ) < Lift21.big (Assembly.receiver.design g).plan R.n := by exact_mod_cast (limits (lower R).s.next).2.1
  have early (z : ℤ) (h1 : a ≤ z) (h2 : z ≤ b) : ¬Tinted (lower R) (!R.m.msg 0) z t := by
    intro h
    have := (F.pure _ ⟨h1,h2⟩ t le_rfl h.1).symm.trans h.2
    cases h' : R.m.msg 0 <;> rw [h'] at this <;> exact Bool.noConfusion this
  unfold pad at h1 h2
  -- the first date
  obtain ⟨x,hx,u,tu,uv,here,past⟩ := first_bad (lower R).ground.regular.right (Set.finite_Icc (a+pad R) (b-pad R))
    (fun _ s => (lower R).M.L.present s ∧ (lower R).hue s = !R.m.msg 0) (y:=z) (by unfold pad; exact ⟨h1,h2⟩) tv
    (fun y hy k => early y (by have := hy.1; unfold pad at this; omega) (by have := hy.2; unfold pad at this; omega) k) bad
  have ut := uv.trans vt
  have hx1 := hx.1
  have hx2 := hx.2
  unfold pad at hx1 hx2
  have clean (y : ℤ) (h1 : a+pad R ≤ y) (h2 : y ≤ b-pad R) (s : Time) (ts : t ≤ s) (su : s < u) :
      ¬Tinted (lower R) (!R.m.msg 0) y s := past y ⟨h1,h2⟩ s ts su
  -- its parent stands at an edge
  obtain ⟨n,T,T0,Tn,L⟩ := reel_exists (lower R) a b tu.le
  have n0 : 0 < n := by
    by_contra no
    obtain rfl : n = 0 := by omega
    rw [T0] at Tn
    exact tu.ne Tn
  have sn : n-1+1 = n := by omega
  have d1 : t ≤ T (n-1) := by have := L.mono (Nat.zero_le (n-1)) (by omega); rwa [T0] at this
  have d2 : T (n-1) < u := by have := L.lt (n-1) (by omega); rwa [sn,Tn] at this
  have mb : ((lower R).M.B:ℤ) = (lower R).s.B := rfl
  have born := L.born (i:=n-1) (x:=x) (d:=!R.m.msg 0) F.up
    (by rw [T0]; exact (le_mul_of_one_le_left zero_le (by norm_num)).trans ((start_late R F.up).trans start))
    (by rw [mb]; omega) (by rw [mb]; omega) (by omega)
    (fun y hy s hs => by
      rw [sn,Tn] at hs
      rw [mb,abs_le] at hy
      exact strip_guard R ((F.place y (by omega) (by omega)).trans (by omega)) (ut.trans F.date) s hs)
    (fun _ => by rw [sn,Tn]; exact F.open' x (by omega) (by omega) u tu ut)
    (by rw [sn,Tn]; exact here)
  rcases born with k|⟨_,_,y,near,k,_⟩
  · exact clean x hx.1 hx.2 _ d1 d2 k
  rw [mb] at near
  have out : y < a+pad R ∨ b-pad R < y := by
    by_contra! no
    exact clean y no.1 no.2 _ d1 d2 k
  unfold pad at out
  rcases out with o|o
  · refine no_creep F tu ut (σ:=1) (E:=a) (J:=true) (.inl ⟨rfl,rfl,rfl⟩) (fun z h1 h2 => ?_) (z:=x) ?_ ?_ here
    · rw [one_mul] at h1 h2
      exact clean z h1 (by linarith)
    · rw [one_mul]; exact hx.1
    unfold pad; omega
  refine no_creep F tu ut (σ:=-1) (E:=-b) (J:=false) (.inr ⟨rfl,rfl,rfl⟩) (fun z h1 h2 => ?_) (z:=x) ?_ ?_ here
  · exact clean z (by linarith) (by linarith)
  · unfold pad; omega
  unfold pad; omega

set_option exponentiation.threshold 6000 in
/-- **The sweep statement.** In one sweep of Q upper dwells each end of a clean interval gives up at most 2^300 widths. -/
theorem sweep_at (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) (init : (lower R).startBirth) : SweepAt R (2^300) := by
  by_cases up : (lower R).n = 0
  · exact sweep_low R up init _
  intro l h le width small strip Y low top u date none a b t t' start tt' span t'u ha hb off broad held
  have w0 : (0:ℤ) < (lower R).s.B := by exact_mod_cast (limits (lower R).s).2.1
  have ratio : ((lower R).s.Q:ℤ)*(lower R).s.B = (lower R).s.next.B := by exact_mod_cast (limits (lower R).s).1.symm
  have huge : 2^53*((lower R).s.B:ℤ) ≤ (lower R).s.next.B := by
    rw [←ratio]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.pow_le_pow_right (by decide) (by decide : 53 ≤ 60)).trans (quick R)) w0.le
  have N0 : (0:ℤ) < (lower R).s.next.B := by exact_mod_cast (limits (lower R).s.next).2.1
  have inY (z : ℤ) (h1 : a ≤ z) (h2 : z ≤ b) : |z-R.x| ≤ Y := by
    rw [abs_le] at ha hb ⊢
    omega
  have near (z : ℤ) (h1 : a ≤ z) (h2 : z ≤ b) : |z-R.x| ≤ 5340*((lower R).s.next.B:ℤ) := (inY z h1 h2).trans top
  have side (z : ℤ) (h1 : a ≤ z) (h2 : z ≤ b) : z+((lower R).s.B:ℤ) ≤ l ∨ h ≤ z := by omega
  have F : Field R a b t t' := by
    refine ⟨big,init,up,start,span,t'u.trans date,near,fun z h1 h2 s ts st => ?_,fun z h1 h2 s ts st => ?_,
      fun z h1 h2 s st => none z (inY z h1 h2) s (st.trans t'u),by omega,by rw [ratio]; omega,held.2.2⟩
    · exact coveredWide R init strip ((near z h1 h2).trans (by change _ ≤ 5370*((lower R).s.next.B:ℤ); omega)) (side z h1 h2) (start.trans ts) ((st.trans t'u).trans date)
    exact not_isolated_wide init strip ((near z h1 h2).trans (by change _ ≤ 5370*((lower R).s.next.B:ℤ); omega)) (side z h1 h2) (start.trans_lt ts) ((st.trans t'u).trans date)
  have good {z : ℤ} (h1 : a+pad R ≤ z) (h2 : z ≤ b-pad R) {v : Time} (vt : v ≤ t') (on : (lower R).present z v) :
      (lower R).hue ((lower R).h z v) = R.m.msg 0 := by
    rcases le_total v t with k|k
    · unfold pad at h1 h2
      exact held.2.2 z ⟨by omega,by omega⟩ v k on
    have := F.middle h1 h2 k vt
    by_contra ne
    refine this ⟨on,?_⟩
    revert ne
    cases (lower R).hue ((lower R).h z v) <;> cases R.m.msg 0 <;> simp
  obtain ⟨a',ca,ona⟩ := F.covered (a+pad R+3*(lower R).s.B) (by unfold pad; omega) (by unfold pad; omega) t' tt' le_rfl
  obtain ⟨b',cb,onb⟩ := F.covered (b-pad R-3*(lower R).s.B) (by unfold pad; omega) (by unfold pad; omega) t' tt' le_rfl
  rw [abs_lt] at ca cb
  have cost : pad R+6*((lower R).s.B:ℤ) ≤ ((2^300:ℕ):ℤ)*(lower R).s.B := by
    have : (2^41:ℤ) ≤ ((2^300:ℕ):ℤ) := by norm_num
    have := mul_le_mul_of_nonneg_right this w0.le
    unfold pad
    generalize ((2^300:ℕ):ℤ)*((lower R).s.B:ℤ) = x at *
    omega
  generalize ((2^300:ℕ):ℤ)*((lower R).s.B:ℤ) = x at cost ⊢
  have p0 : 0 ≤ pad R := by unfold pad; omega
  have p1 : 2^9*pad R ≤ b-a := by unfold pad; omega
  have p2 : ((lower R).s.B:ℤ) ≤ pad R := by unfold pad; omega
  generalize pad R = y at *
  exact ⟨a',b',by omega,by omega,by omega,by omega,⟨ona,good (by omega) (by omega) le_rfl ona⟩,
    ⟨onb,good (by omega) (by omega) le_rfl onb⟩,fun z hz v vt on => good (by have := hz.1; omega) (by have := hz.2; omega) vt on⟩

#print axioms no_creep
#print axioms sweep_at
end
end Gacs.Paper.Frontier.HueFilm
