module

public import Mine.TracesDepth
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! A chain of links read at staggered dates stands as one chain while its first member lives. Its first broken pitch
would have been open on one side at its last read, while both its links are there from their readings on. So that read
came before the link to the pitch before it was read, and the loss less than one dwell after. The donor itself is never
the broken pitch. Losses elsewhere in the band, also that of the pitch being refilled, do not matter. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

theorem World.chain_right (W : World L R h z₀ z₁ M J D Ev) {x : ℤ} {s E : ℝ} (c : ℤ → ℝ) (lx : L ≤ x)
    (sE : s ≤ E) (top : E ≤ z₁) (tie : ∀ m, x < m → m ≤ R → J m (c m) ∧ z₀ ≤ c m ∧ c m ≤ s)
    (step : ∀ m, x < m → m < R → c (m+1) ≤ c m ∧ c m ≤ c (m+1)+5*h)
    (stay : ∀ u, c (x+1) ≤ u → u ≤ E → M x u)
    (none : ∀ y t w, x < y → y < R → D y t w → t < c y → c y < w → E < w) :
    ∀ z, s ≤ z → z ≤ E → right J R x z := by
  have pos := W.pos
  let F := Ev.filter fun w => ∃ y t, x < y ∧ y < R ∧ D y t w ∧ c y < w ∧ w ≤ E
  have breaks {m : ℤ} {z : ℝ} (xm : x < m) (mR : m ≤ R) (cz : c m ≤ z) (zE : z ≤ E) (gone : ¬J m z) :
      ∃ y t w, x < y ∧ y < R ∧ D y t w ∧ c y < w ∧ w ≤ z := by
    obtain ⟨on,lo,-⟩ := tie m xm mR
    obtain ⟨y,t,w,hy,ly,yR,d,a,b⟩ := W.cut (by omega) mR lo cz (by linarith) on gone
    rcases hy with rfl|rfl
    · exact ⟨y,t,w,xm,yR,d,a,b⟩
    rcases (show x = m-1 ∨ x < m-1 by omega) with eq|lt
    · refine ((W.short d).2.2.2 ?_).elim
      rw [←eq]
      refine stay w ?_ (by linarith)
      rw [show x+1 = m by omega]; exact a.le
    refine ⟨m-1,t,w,lt,yR,d,?_,b⟩
    by_contra! early
    have ⟨u,v⟩ := step (m-1) lt (by omega)
    rw [show m-1+1 = m by ring] at u v
    have back := W.back ly yR lo a.le early (by have := (tie (m-1) lt (by omega)).2.2; linarith) (W.ends on).1
      (W.short d).2.2.2 (W.ends (tie (m-1) lt (by omega)).1).2
    linarith
  intro z sz zE m xm mR
  by_contra gone
  have some₁ : F.Nonempty := by
    obtain ⟨y,t,w,xy,yR,d,a,b⟩ := breaks xm mR ((tie m xm mR).2.2.trans sz) zE gone
    exact ⟨w,Finset.mem_filter.mpr ⟨(W.short d).2.2.1,y,t,xy,yR,d,a,by linarith⟩⟩
  obtain ⟨w,hw,least⟩ := Finset.exists_min_image F id some₁
  obtain ⟨-,y,t,xy,yR,d,cw,wE⟩ := Finset.mem_filter.mp hw
  obtain ⟨tw,wt,-,-⟩ := W.short d
  have far : c y ≤ t := by
    by_contra! near
    exact (none y t w xy yR d near cw).not_ge wE
  have whole {n : ℤ} (xn : x < n) (nR : n ≤ R) (cn : c n ≤ t) : J n t := by
    by_contra gone
    obtain ⟨y',t',w',xy',yR',d',a,b⟩ := breaks xn nR cn (by linarith) gone
    have := least w' (Finset.mem_filter.mpr ⟨(W.short d').2.2.1,y',t',xy',yR',d',a,by linarith⟩)
    simp only [id] at this
    linarith
  exact W.last d ⟨whole xy yR.le far,whole (by omega) (by omega) ((step y xy yR).1.trans far)⟩

theorem World.chain_left (W : World L R h z₀ z₁ M J D Ev) {x : ℤ} {s E : ℝ} (c : ℤ → ℝ) (xR : x < R)
    (sE : s ≤ E) (top : E ≤ z₁) (tie : ∀ m, L ≤ m → m ≤ x → J m (c m) ∧ z₀ ≤ c m ∧ c m ≤ s)
    (step : ∀ m, L ≤ m → m < x → c m ≤ c (m+1) ∧ c (m+1) ≤ c m+5*h)
    (stay : ∀ u, c x ≤ u → u ≤ E → M x u)
    (none : ∀ y t w, L ≤ y → y < x → D y t w → t < c (y+1) → c (y+1) < w → E < w) :
    ∀ z, s ≤ z → z ≤ E → left J L x z := by
  intro z a b
  refine flip_right.mp (W.flip.chain_right (x:=-x) (fun m => c (1-m)) (by omega) sE top (fun m l r => ?_) (fun m l r => ?_)
    (fun u p q => ?_) (fun y t w l r d p q => ?_) z a b)
  · exact tie (1-m) (by omega) (by omega)
  · have := step (-m) (by omega) (by omega)
    rw [show -m+1 = 1-m by ring] at this
    simpa [show 1-(m+1) = -m by ring] using this
  · simp only [neg_neg]
    refine stay u ?_ q
    simpa using p
  exact none (-y) t w (by omega) (by omega) d (by rwa [show -y+1 = 1-y by ring]) (by rwa [show -y+1 = 1-y by ring])
end
end Gacs.Paper.Frontier.Front

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (Td : T ≤ dusk j v) (gd : dawn j v+j.s.high ≤ g)
include q f init big Td gd

/-- The stored depth to the right as a chain of links, each read at most two dwells before the one before it. -/
theorem Urgent.depth_right_dates (hh : r.R < j.s.Q) (N : ℕ) : ∀ k s, k+N = r.R → g+((N:ℕ):Time)*(2*j.s.high) ≤ s →
    s ≤ T → member j.A (Seventeen.baseAt j.A e.y k) s → N < depthAt j.A (Seventeen.baseAt j.A e.y k) s true →
    ∃ c : ℕ → Time, ∀ m, k ≤ m → m < r.R → e.tied m (c m) ∧ g ≤ c m ∧ c m ≤ s ∧ (m = k → s ≤ c m+2*j.s.high) ∧
      (m+1 < r.R → c (m+1) ≤ c m ∧ c m ≤ c (m+1)+2*j.s.high) := by
  induction N with
  | zero => intro k s kr _ _ _ _; exact ⟨fun _ => s,fun m km mr => by omega⟩
  | succ N ih =>
    intro k s kr lo sT live deep
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    obtain ⟨u,us,su,here,there,meet,far⟩ := q.depth_link f init big Td gd (k:=k) (m:=k+1) (by omega) (by omega)
      (forward_site j.A e.y k) ((add_le_add_left le_self_add _).trans lo) sT live deep
    have gu : g+((N:ℕ):Time)*(2*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans su.le)
    obtain ⟨c,hc⟩ := ih (k+1) u (by omega) gu (us.le.trans sT) there far
    refine ⟨fun m => if m = k then u else c m,fun m km mr => ?_⟩
    rcases eq_or_lt_of_le km with rfl|lt
    · simp only [ite_true]
      refine ⟨⟨here,there,joint_contact.mpr meet⟩,le_self_add.trans gu,us.le,fun _ => su.le,fun more => ?_⟩
      obtain ⟨-,-,x,y,-⟩ := hc (k+1) le_rfl more
      rw [ite_eq_right (by omega)]
      exact ⟨x,y rfl⟩
    obtain ⟨x₁,x₂,x₃,-,x₅⟩ := hc m lt mr
    beta_reduce
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨x₁,x₂,x₃.trans us.le,fun h => by omega,x₅⟩

/-- The same to the left. The link m joins the pitches m and m+1. -/
theorem Urgent.depth_left_dates (ll : 0 < r.L) (N : ℕ) : ∀ k s, k < j.s.Q → k+1 = r.L+N →
    g+((N:ℕ):Time)*(2*j.s.high) ≤ s → s ≤ T → member j.A (Seventeen.baseAt j.A e.y k) s →
    N < depthAt j.A (Seventeen.baseAt j.A e.y k) s false →
    ∃ c : ℕ → Time, ∀ m, r.L ≤ m+1 → m < k → e.tied m (c m) ∧ g ≤ c m ∧ c m ≤ s ∧ (m+1 = k → s ≤ c m+2*j.s.high) ∧
      (r.L ≤ m → c (m-1) ≤ c m ∧ c m ≤ c (m-1)+2*j.s.high) := by
  induction N with
  | zero => intro k s _ kl _ _ _ _; exact ⟨fun _ => s,fun m ml mk => by omega⟩
  | succ N ih =>
    intro k s on kl lo sT live deep
    obtain ⟨k,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    obtain ⟨u,us,su,here,there,meet,far⟩ := q.depth_link f init big Td gd (k:=k+1) (m:=k) on (by omega)
      (prior_site j.A e.y k) ((add_le_add_left le_self_add _).trans lo) sT live deep
    have gu : g+((N:ℕ):Time)*(2*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans su.le)
    obtain ⟨c,hc⟩ := ih k u (by omega) (by omega) gu (us.le.trans sT) there far
    refine ⟨fun m => if m = k then u else c m,fun m ml mk => ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp mk) with rfl|lt
    · simp only [ite_true]
      refine ⟨⟨there,here,joint_back.mpr meet⟩,le_self_add.trans gu,us.le,fun _ => su.le,fun more => ?_⟩
      obtain ⟨-,-,x,y,-⟩ := hc (m-1) (by omega) (by omega)
      rw [ite_eq_right (by omega)]
      exact ⟨x,y (by omega)⟩
    obtain ⟨x₁,x₂,x₃,-,x₅⟩ := hc m ml lt
    beta_reduce
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact ⟨x₁,x₂,x₃.trans us.le,fun h => by omega,x₅⟩
end

/-- A pitch n of the donor's chain, beyond the donor of pitch k, was read for the last time before its link towards k was
there at o, and gone after: it was lost less than a dwell after it was joined. -/
def snapped (e : j.RecoveryWindow) (r : Rims j.s) (v g w a : Time) (k : ℕ) (dir : Bool) : Prop :=
  ∃ n t' w' o, e.Loss r v w n t' w' ∧ g ≤ o ∧ o ≤ a ∧ t' < o ∧ o < w' ∧
    if dir then k+1 < n ∧ e.tied (n-1) o else n+1 < k ∧ e.tied n o

/-- A refill of the band is anchored from birth unless its donor's chain snapped. -/
theorem Urgent.anchored_of_chain (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (seen : e.planted r c (dusk j v))
    (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ dusk j v) (h : e.Refill v k a t w)
    (late : dawn j v+j.s.high ≤ g) (ga : g+46*j.s.high ≤ a) (loyal : e.unretired r v g w)
    (sound : ∀ dir, ¬e.snapped r v g w a k dir) : e.anchored r k a := by
  have ll := lane.l
  have hh := lane.h
  have on : k < j.s.Q := by omega
  have thin : r.R ≤ r.L+21 := by
    have := r.middle (by omega) (by omega)
    unfold delta at this
    omega
  have loss := q.refill_loss f init big lane seen hw kl kr le_rfl h
  obtain ⟨dir,u,grant⟩ := h.born
  have long : a+260*j.s.high < t := last_margin h.run (born_full f grant).ge (q.loss_ready lane hw loss).1
  have big' {s t : Time} (st : s ≤ t) (z : Time) : z+s*j.s.high ≤ z+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have at₀ : a+4*j.s.high ≤ t := (big' (by norm_num) a).trans long.le
  have tw := h.act.before.le
  have aw : a+4*j.s.high ≤ w := at₀.trans tw
  have new : member j.A (Seventeen.baseAt j.A e.y k) a := h.run.live a ⟨le_rfl,h.run.first⟩
  obtain ⟨-,-,can,wish,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : g+45*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (ga.trans grant.short.le))
    ring
  have low : v+45560*j.s.high ≤ g := (big' (by norm_num) v).trans (le_self_add.trans late)
  have gu' : g ≤ u := le_self_add.trans gu
  have ua := grant.before.le
  have ud : u ≤ dusk j v := (ua.trans (le_self_add.trans aw)).trans hw
  have meet := (grant.parent j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((tw.trans hw).trans (dusk_room j v))) (low.trans gu') le_rfl)
    grant.before h.run.first).2
  -- the donor m, and its depth at the read before the offer
  have donor {m : ℕ} (on' : m < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m) :
      (∀ z, a ≤ z → z ≤ w → z ≤ a+4*j.s.high → member j.A (Seventeen.baseAt j.A e.y m) z) ∧ ∃ s, g+43*j.s.high ≤ s ∧ s ≤ a ∧ a ≤ s+3*j.s.high ∧
        member j.A (Seventeen.baseAt j.A e.y m) s ∧ 21 < depthAt j.A (Seventeen.baseAt j.A e.y m) s dir := by
    rw [eq] at can wish
    have here : member j.A (Seventeen.baseAt j.A e.y m) u := (actor_kind _).symm.trans can.1
    have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind.live := by
      rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind = .member from here]; trivial
    refine ⟨?_,?_⟩
    · intro z az zw zs
      by_cases band : r.L ≤ m ∧ m < r.R
      · refine q.lives f init big lane seen hw late loyal band.1 band.2 gu' (ua.trans az) zw ?_ here
          can.2.2.2.2.2.2.1
        refine zs.trans_lt ((add_lt_add_left grant.short _).trans_le (le_trans (le_of_eq ?_)
          (big' (show (5:Time) ≤ 42 by norm_num) u)))
        change u+j.s.high+4*j.s.high = _
        ring
      exact q.outer seen on' (by omega) ((le_self_add.trans late).trans (gu'.trans (ua.trans az))) (zw.trans hw)
    obtain ⟨s,su,us,made⟩ := recent_input j.ground
      (Support.inspect (q.early_tests on' (ud.trans (dusk_room j v))) (low.trans gu') le_rfl) act (by
        refine le_trans ?_ (le_add_self.trans gu)
        exact le_mul_of_one_le_left zero_le (by norm_num))
    have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y m) s)
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y m) u)).2 := j.physical (atTime j.A.h s) _ _ made
    have ann := wish_read rule (by
      intro no
      exact Kind.noConfusion ((show Kind.member = Kind.vac from here.symm.trans no))) wish
    refine ⟨s,?_,su.le.trans ua,?_,ann.1.2.1,?_⟩
    · refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans us.le))
      ring
    · refine grant.short.le.trans ((add_le_add_left us.le _).trans (le_of_eq ?_))
      change s+2*j.s.high+j.s.high = _
      ring
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have back (N : ℕ) (hN : N ≤ 20) {s : Time} (hs : g+43*j.s.high ≤ s) : g+((N:ℕ):Time)*(2*j.s.high) ≤ s := by
    refine le_trans ?_ hs
    rw [←mul_assoc]
    refine big' ?_ g
    have : ((N:ℕ):Time) ≤ 20 := by exact_mod_cast hN
    calc ((N:ℕ):Time)*2 ≤ 20*2 := mul_le_mul_of_nonneg_right this zero_le
      _ ≤ 43 := by norm_num
  have ga' : g ≤ a := gu'.trans ua
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨Ev,W⟩ := q.world f init big lane seen hw late loyal
  have fin : ((a+4*j.s.high:Time):ℝ) = a+4*j.s.high := by push_cast; ring
  have top : (a:ℝ)+4*j.s.high ≤ w := by rw [←fin]; exact_mod_cast aw
  have own (u : ℝ) (l : (a:ℝ) ≤ u) (h' : u ≤ a+4*j.s.high) : e.Mem k u := by
    obtain ⟨u,rfl⟩ := real_date l
    exact mem_iff.mpr (h.run.live u ⟨by exact_mod_cast l,(by rw [←fin] at h'; exact_mod_cast h' : u ≤ _).trans at₀⟩)
  cases dir
  · right
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    obtain ⟨old,s,gs,sa,sh,ms,deep⟩ := donor (m:=n) (by omega) (prior_site j.A e.y n)
    obtain ⟨c,hc⟩ := q.depth_left_dates (r:=r) f init big hw late (by omega) (n+1-r.L) n s (by omega) (by omega)
      (back _ (by omega) gs) (sa.trans (le_self_add.trans aw)) ms (lt_of_le_of_lt (by omega) deep)
    have there : e.tied n a := ⟨old a le_rfl (le_self_add.trans aw) le_self_add,new,joint_back.mpr meet⟩
    let C : ℤ → ℝ := fun m => if m = n+1 then a else c (m-1).toNat
    have Cin {m : ℕ} (mn : m < n) : C ((m:ℤ)+1) = c m := by
      simp only [C]; rw [ite_eq_right (by omega)]; congr 2; omega
    have Ctop : C ((n:ℤ)+1) = a := by simp [C]
    have run := W.chain_left (x:=((n+1:ℕ):ℤ)) (s:=a) (E:=a+4*j.s.high) C (by omega) (by linarith) top
      (fun m l r => ?_) (fun m l r => ?_) (fun u l h' => own u (by simpa [Ctop] using l) h') (fun y t₁ w₁ l r d cl cr => ?_)
    · intro z hz
      refine (left_iff (by omega)).mp (run z (by exact_mod_cast hz.1) ?_)
      rw [←fin]; exact_mod_cast hz.2
    · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
      rcases eq_or_lt_of_le (show m ≤ n by omega) with rfl|lt
      · rw [Ctop]; exact ⟨tie_iff.mpr there,by exact_mod_cast ga',le_rfl⟩
      rw [Cin lt]
      obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m (by omega) lt
      exact ⟨tie_iff.mpr x₁,by exact_mod_cast x₂,by exact_mod_cast x₃.trans sa⟩
    · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
      rcases eq_or_lt_of_le (show m+1 ≤ n by omega) with eq|lt
      · have e₁ : ((m:ℤ)+1+1) = (n:ℤ)+1 := by omega
        rw [e₁,Ctop,Cin (by omega)]
        obtain ⟨-,-,x₃,x₄,-⟩ := hc m (by omega) (by omega)
        have y₁ : (s:ℝ) ≤ c m+2*j.s.high := by exact_mod_cast x₄ eq
        have y₂ : (a:ℝ) ≤ s+3*j.s.high := by exact_mod_cast sh
        exact ⟨by exact_mod_cast x₃.trans sa,by linarith⟩
      have e₁ : ((m:ℤ)+1+1) = ((m+1:ℕ):ℤ)+1 := by omega
      rw [e₁,Cin lt,Cin (by omega)]
      obtain ⟨y₁,y₂⟩ := (hc (m+1) (by omega) lt).2.2.2.2 (by omega)
      rw [Nat.add_sub_cancel] at y₁ y₂
      have y₂' : (c (m+1):ℝ) ≤ c m+2*j.s.high := by exact_mod_cast y₂
      exact ⟨by exact_mod_cast y₁,by linarith⟩
    obtain ⟨m,t₂,w₂,rfl,rfl,rfl,loss',gw⟩ := d
    by_contra! soon
    rcases eq_or_lt_of_le (show m ≤ n by omega) with rfl|lt
    · rw [Ctop] at cr
      exact loss'.gone (old w₂ (by exact_mod_cast cr.le) loss'.stop (by rw [←fin] at soon; exact_mod_cast soon))
    refine sound false ?_
    rw [Cin lt] at cl cr
    obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m (by omega) lt
    exact ⟨m,t₂,w₂,c m,loss',x₂,x₃.trans sa,by exact_mod_cast cl,by exact_mod_cast cr,by simpa using ⟨by omega,x₁⟩⟩
  left
  obtain ⟨old,s,gs,sa,sh,ms,deep⟩ := donor (m:=k+1) (by omega) (forward_site j.A e.y k)
  obtain ⟨c,hc⟩ := q.depth_right_dates (r:=r) f init big hw late (by omega) (r.R-(k+1)) (k+1) s (by omega)
    (back _ (by omega) gs) (sa.trans (le_self_add.trans aw)) ms (lt_of_le_of_lt (by omega) deep)
  have there : e.tied k a := ⟨new,old a le_rfl (le_self_add.trans aw) le_self_add,joint_contact.mpr meet⟩
  let C : ℤ → ℝ := fun m => if m = k+1 then a else c (m-1).toNat
  have Cin {m : ℕ} (mn : k < m) : C ((m:ℤ)+1) = c m := by
    simp only [C]; rw [ite_eq_right (by omega)]; congr 2; omega
  have Ctop : C ((k:ℤ)+1) = a := by simp [C]
  have run := W.chain_right (x:=(k:ℤ)) (s:=a) (E:=a+4*j.s.high) C (by omega) (by linarith) top
    (fun m l r => ?_) (fun m l r => ?_) (fun u l h' => own u (by simpa [Ctop] using l) h') (fun y t₁ w₁ l r d cl cr => ?_)
  · intro z hz
    refine right_iff.mp (run z (by exact_mod_cast hz.1) ?_)
    rw [←fin]; exact_mod_cast hz.2
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl|lt
    · rw [Ctop]; exact ⟨tie_iff.mpr there,by exact_mod_cast ga',le_rfl⟩
    rw [Cin lt]
    obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m lt (by omega)
    exact ⟨tie_iff.mpr x₁,by exact_mod_cast x₂,by exact_mod_cast x₃.trans sa⟩
  · obtain ⟨m,rfl⟩ : ∃ m' : ℕ, m = m'+1 := ⟨(m-1).toNat,by omega⟩
    have e₁ : ((m:ℤ)+1+1) = ((m+1:ℕ):ℤ)+1 := by omega
    rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl|lt
    · rw [Ctop,e₁,Cin (by omega)]
      obtain ⟨-,-,x₃,x₄,-⟩ := hc (k+1) le_rfl (by omega)
      have y₁ : (s:ℝ) ≤ c (k+1)+2*j.s.high := by exact_mod_cast x₄ rfl
      have y₂ : (a:ℝ) ≤ s+3*j.s.high := by exact_mod_cast sh
      exact ⟨by exact_mod_cast x₃.trans sa,by linarith⟩
    rw [e₁,Cin (by omega),Cin lt]
    obtain ⟨y₁,y₂⟩ := (hc m lt (by omega)).2.2.2.2 (by omega)
    have y₂' : (c m:ℝ) ≤ c (m+1)+2*j.s.high := by exact_mod_cast y₂
    exact ⟨by exact_mod_cast y₁,by linarith⟩
  obtain ⟨m,t₂,w₂,rfl,rfl,rfl,loss',gw⟩ := d
  by_contra! soon
  obtain ⟨m,rfl⟩ : ∃ n, m = n+1 := ⟨m-1,by omega⟩
  push_cast at cl cr
  rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl|lt
  · rw [Ctop] at cr
    exact loss'.gone (old w₂ (by exact_mod_cast cr.le) loss'.stop (by rw [←fin] at soon; exact_mod_cast soon))
  refine sound true ?_
  rw [Cin lt] at cl cr
  obtain ⟨x₁,x₂,x₃,-,-⟩ := hc m lt (by omega)
  exact ⟨m+1,t₂,w₂,c m,loss',x₂,x₃.trans sa,by exact_mod_cast cl,by exact_mod_cast cr,by simpa using ⟨by omega,x₁⟩⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.anchored_of_chain
