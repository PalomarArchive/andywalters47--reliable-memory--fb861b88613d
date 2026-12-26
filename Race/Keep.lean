module

public import Race.Fort

/-! §§13.2, 14.6, 15. The whole home stays whole. A germ is late for a short time only, its ports are quiet, and its timer
does not run out. So the home keeps its cells until its center has finished its last wait. -/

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
namespace Ripe
variable {g : Goal} {e : Round g} {c x y z : ℤ} {i : Address e.j.s} {r : Bool} {a p m n v : ℕ} {t q : Time} {G : ℕ → Prop}

/-- The date before which no germ is late. -/
def lateFrom (s : Level) : Time := ((132*(s.U-1-12000*s.Q):ℕ):Time)*s.low

theorem oldResidence {s : Level} {i : Input (Control.S s)} {d : D s} (step : Follows i d) (_old : i.center.2.kind = .germ ∨ i.center.2.kind = .latent)
    (on : d.kind = .germ) : d.residence = i.center.2.nextResidence := by
  obtain ⟨x,eq⟩ := step.on (on.trans_ne (by decide))
  rw [eq,put_residence]
  exact ite_eq_right fun h => Kind.noConfusion ((step.kind.symm.trans on).symm.trans h)

/-- The calls which a germ has spent as a late one are paid by the time. -/
theorem residence (seed : Seeded) (space : farBand e.j.s e.x c 0) (cap : t ≤ byFinish (installed g).plan e.j.n) (on : here e c i t) :
    (col e.j c i.val t).residence.val = 0 ∨
      lateFrom e.j.s + (((col e.j c i.val t).residence.val-1:ℕ):Time)*e.j.s.low ≤ t := by
  suffices ∀ m : ℕ, ∀ t : Time, ⌊t⌋₊ = m → t ≤ byFinish (installed g).plan e.j.n → here e c i t →
      ((col e.j c i.val t).residence.val = 0 ∨ lateFrom e.j.s + (((col e.j c i.val t).residence.val-1:ℕ):Time)*e.j.s.low ≤ t)
    from this _ t rfl cap on
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t date cap on
    have live : (col e.j c i.val t).kind.live := by rw [show (col e.j c i.val t).kind = .germ from on.1]; decide
    obtain ⟨q,z,older,lag,zq,delay,same,there,act⟩ := priorWide (seed g e.j) e.waiting.1 space cap live
    have early : q ≤ t := le_self_add.trans lag
    have prev := previousKind act (((installed g).present _ _).mp there) on.1
    have res := oldResidence act prev on.1
    by_cases late : (col e.j c i.val q).late
    swap
    · left
      rw [res]
      change ((col e.j c i.val q).nextResidence).val = 0
      rw [D.nextResidence,ite_eq_right late]; rfl
    right
    have old : (col e.j c i.val q).kind = .germ := prev.resolve_right late.1.2
    have was : here e c i q := ⟨old,(congrArg Subtype.val (captured act old on.1).1).symm.trans on.2⟩
    have step : (col e.j c i.val t).residence.val ≤ (col e.j c i.val q).residence.val + 1 := by
      rw [res]
      change ((col e.j c i.val q).nextResidence).val ≤ _
      rw [D.nextResidence,ite_eq_left late]; exact min_le_right _ _
    have was' : here e c i z := by
      have a : (col e.j c i.val q).kind = .germ ∧ (col e.j c i.val q).core.val.addr.val = i.val := was
      rw [same] at a; exact a
    have zt := (Nat.floor_mono zq.le).trans_lt (older.trans_eq date)
    have capZ := (zq.le.trans early).trans cap
    rcases ih _ zt z rfl capZ was' with none|paid
    · have cost := wideCost (seed g e.j) e.waiting.1 space (early.trans cap) i old (Subtype.ext was.2)
      have ticks : 132*(e.j.s.U-1-12000*e.j.s.Q) ≤ ticksAt (col e.j c i.val q) := by
        have l := late.2.2.2.2
        unfold ticksAt
        have : 132*(col e.j c i.val q).core.val.age.val = p₁*(col e.j c i.val q).core.val.age.val := rfl
        have : (e.j.s).U = ((installed g).lev e.j.n).U := rfl
        have : (e.j.s).Q = ((installed g).lev e.j.n).Q := rfl
        omega
      rw [←same] at none
      rw [show (col e.j c i.val t).residence.val-1 = 0 by omega,Nat.cast_zero,zero_mul,add_zero]
      exact ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ticks) zero_le).trans cost).trans early
    · rw [←same] at paid
      rcases Nat.eq_zero_or_pos ((col e.j c i.val q).residence.val) with zero|pos
      · rw [show (col e.j c i.val t).residence.val-1 = 0 by omega,Nat.cast_zero,zero_mul,add_zero]
        exact (le_self_add.trans paid).trans (zq.le.trans early)
      · refine le_trans ?_ delay
        have le : (((col e.j c i.val t).residence.val-1:ℕ):Time) ≤ (((col e.j c i.val q).residence.val-1:ℕ):Time)+1 := by
          exact_mod_cast (by omega : (col e.j c i.val t).residence.val-1 ≤ (col e.j c i.val q).residence.val-1+1)
        calc _ ≤ lateFrom e.j.s + (((col e.j c i.val q).residence.val-1:ℕ):Time)*e.j.s.low + e.j.s.low := by
              rw [add_assoc]
              refine add_le_add_right ((mul_le_mul_of_nonneg_right le zero_le).trans (le_of_eq (by ring))) _
          _ ≤ _ := add_le_add_left paid _

/-- Before dusk no germ near the round has spent all its calls. -/
theorem unexpired (seed : Seeded) (space : farBand e.j.s e.x c 0) (cap : t ≤ dusk e) (on : here e c i t) :
    ¬(col e.j c i.val t).expired := by
  rintro ⟨_,full⟩
  have b := (duskBudget e).1
  have paid := (residence seed space ((cap.trans le_self_add).trans b) on)
  have res : (col e.j c i.val t).residence.val = 100*e.j.s.U := full
  have U := deepU e
  rw [res] at paid
  have paid := paid.resolve_left (by omega)
  have early := e.early
  have ratio : 2*e.j.s.high ≤ 3*e.j.s.low := (limits e.j.s).2.2.2.2
  have lo : 0 < e.j.s.low := (limits e.j.s).2.2.1
  have bill : (2*(132*(e.j.s.U-1-12000*e.j.s.Q)+(100*e.j.s.U-1)):ℕ)*e.j.s.low ≤ ((2*(2*scale e.j.s+duskCalls e.j.s):ℕ):Time)*e.j.s.high := by
    unfold dusk at cap
    unfold lateFrom at paid
    have := paid.trans (cap.trans (add_le_add_left early _))
    have := mul_le_mul_of_nonneg_left this (zero_le (a:=(2:Time)))
    push_cast at this ⊢
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · ring
    · unfold scale; push_cast; ring
  have bill : (2*(132*(e.j.s.U-1-12000*e.j.s.Q)+(100*e.j.s.U-1)):ℕ)*e.j.s.low ≤ ((3*(2*scale e.j.s+duskCalls e.j.s):ℕ):Time)*e.j.s.low := by
    refine bill.trans ?_
    have := mul_le_mul_of_nonneg_left ratio (zero_le (a:=((2*scale e.j.s+duskCalls e.j.s:ℕ):Time)))
    push_cast at this ⊢
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
  have := Nat.cast_le.mp (le_of_mul_le_mul_right bill lo)
  have u : e.j.s.U = 2*e.j.s.compute + scale e.j.s + 13*e.j.s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale
    ring
  have k : 1024*scale e.j.s ≤ e.j.s.compute := by
    rw [Level.compute,mul_assoc e.j.s.plan.K,mul_assoc e.j.s.plan.K]
    exact Nat.mul_le_mul_right _ (room1024 e)
  have big : 400000000*e.j.s.Q ≤ scale e.j.s := by
    have p : 1 ≤ e.j.s.next.P := (Eleven.lengths e.j.s.plan (e.j.s.n+1)).2.2.1
    exact Nat.mul_le_mul_right _ ((huge g).trans (Nat.le_mul_of_pos_right _ p))
  unfold duskCalls at this
  omega
#print axioms unexpired

/-- A germ whose timer has more than one call left stands. -/
theorem standStep {s : Level} {i : Input (Control.S s)} {d : D s} (step : Follows i d) (old : i.center.2.kind = .germ)
    (early : ¬atCut i) (rest : 2 ≤ Fourteen.left i.center.2.death) : d.kind = .germ := by
  by_cases ch : charged i
  swap
  · exact (calmStep step old ch early).1
  have timer : timerOut i = Fourteen.next i.center.2.death := by rw [timerOut,ite_eq_left ch]
  have shape : change i = living i := by
    rw [change,ite_eq_right (by rw [old]; decide),ite_eq_right (by rw [old]; decide)]
  rw [step.kind,shape]
  cases h : Fourteen.next i.center.2.death with
  | none => have := (Fourteen.last i.center.2.death (by decide)).1.mp h; omega
  | some y =>
    have : living i = proceed i y := by rw [living,timer,h]; exact ite_eq_right fun q => early q.1
    rw [this]; exact old

/-- A cell of the whole home has quiet ports. -/
theorem quiet (seed : Seeded) (space : |c-e.x| ≤ 90*big (installed g).plan e.j.n) (from₀ : t ≤ e.stop) (le : t ≤ q) (cap : q ≤ dusk e)
    (row : ∀ v, t ≤ v → v ≤ q → rowed e c v) (X : spot e x) : quietPorts (atCol e.j c (center e.j.s + x) q) := by
  have B0 : (0:ℤ) < e.j.s.B := by have := e.j.M.width; exact_mod_cast this
  have bigB : (big (installed g).plan e.j.n:ℤ) = (e.j.s.Q:ℤ)*e.j.s.B := by exact_mod_cast (limits e.j.s).1
  have Q0 := (stages e.j.s).1
  have big0 : (0:ℤ) ≤ big (installed g).plan e.j.n := by rw [bigB]; positivity
  have b := (duskBudget e).1
  have paid : q ≤ byFinish (installed g).plan e.j.n := (cap.trans le_self_add).trans b
  intro r
  rcases actualSide e.j (body e.j c (center e.j.s + x)) q r with none|⟨z,near',live,eq⟩
  · left
    have : ((atCol e.j c (center e.j.s + x) q).side r).2 = blankData e.j.s := none
    rw [this]; rfl
  have eq : ((atCol e.j c (center e.j.s + x) q).side r).2 = e.j.data z q := eq
  rw [eq]
  have d1 : |z - body e.j c (center e.j.s + x)| < 2*(e.j.s.B:ℤ) := by
    have : (e.j.M.B:ℤ) = e.j.s.B := rfl
    rw [abs_lt]
    cases r <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near' <;> omega
  have germ : (e.j.data z q).kind = .germ := by
    by_contra no
    exact alone (i:=⟨center e.j.s + x,X⟩) seed (by linarith) from₀ le cap row d1 ⟨live,no⟩
  have wide : |z - c| ≤ 4*big (installed g).plan e.j.n := by
    have : z - c = (z - body e.j c (center e.j.s + x)) + x*e.j.s.B := by unfold body; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos B0,bigB]
    have l : |x| ≤ 3*e.j.s.Q := by
      unfold spot at X; rw [Set.mem_Ico] at X
      have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
      rw [abs_le]; omega
    have := mul_le_mul_of_nonneg_right l B0.le
    have h : (2:ℤ)*e.j.s.B ≤ (e.j.s.Q:ℤ)*e.j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
    linarith
  have band : farBand e.j.s e.x z 0 := by
    unfold farBand
    have : big e.j.s.plan e.j.s.n = big (installed g).plan e.j.n := rfl
    rw [this]
    have := abs_add_le (z-c) (c-e.x)
    rw [show z-c+(c-e.x) = z-e.x by ring] at this
    push_cast; linarith
  have spot' : body e.j z (centerAddress e.j.s).val = z := by
    have : (centerAddress e.j.s).val = center e.j.s := rfl
    unfold body; rw [this]; ring
  have own : col e.j z (centerAddress e.j.s).val q = e.j.data z q := by unfold col; rw [spot']
  obtain ⟨u,w,_,_,_,_,_,there,act⟩ := priorWide (seed g e.j) e.waiting.1 band paid (i:=centerAddress e.j.s) (by rw [own]; exact live)
  have prev := previousKind act (((installed g).present _ _).mp there) (by rw [own]; exact germ)
  have := intend act prev (by rw [own]; exact live) (!r)
  rwa [own] at this
#print axioms quiet

/-- The length of a stage of a full home. -/
def leg (e : Round g) : ℕ := 5*(e.j.s.plan.R*e.j.s.Q)

/-- The stage of a cell: its end is in G, and its start is in G or past. -/
def Staged (G : ℕ → Prop) (N : ℕ) {s : Level} (d : Cell s) : Prop :=
  d.age.val ≤ d.stageEnd.val ∧ G d.stageEnd.val ∧ (d.stageStart.val < d.age.val ∨ G d.stageStart.val) ∧
    d.stageEnd.val ≤ d.stageStart.val + N

/-- The home is whole at the dates p … n and its center has not finished its last wait. -/
structure Fort (e : Round g) (c : ℤ) (G : ℕ → Prop) (p n : ℕ) : Prop where
  shape : ∀ v : ℕ, p ≤ v → v ≤ n → Shape e c v
  last : ∀ x v, spot e x → p ≤ v → v < n → (home e c G).A x v = e.j.s.U-2 → (home e c G).W x v ≠ 1
  stage : ∀ x (v : ℕ), spot e x → p ≤ v → v ≤ n → Staged G (leg e) (at' e c x v).core.val

theorem spot0 (e : Round g) : spot e 0 := by
  have := (stages e.j.s).1
  have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
  unfold spot
  rw [Set.mem_Ico]; omega

theorem atGrid (t : Time) : at' e c x t = at' e c x (⌊t⌋₊:ℕ) := by
  unfold at' col Stage.data
  exact congrArg (fun h => (e.j.cell h).2) (Nineteen.grid (installed g).qread e.j.w e.j.n _ t)

theorem homeNear (H : housed e c) (X : spot e x) : near (installed g).plan e.j.n e.x (body e.j c (center e.j.s + x)) := H ⟨_,X⟩

theorem homeSafe (H : housed e c) (X : spot e x) : inner (installed g).plan e.j.n e.x (body e.j c (center e.j.s + x)) :=
  (nearGuard (homeNear H X)).home

theorem homeMid (H : housed e c) : |c-e.x| ≤ 79*big (installed g).plan e.j.n := by
  have h := homeNear H (spot0 e)
  have : body e.j c (center e.j.s + 0) = c := by unfold Pressure.body; ring
  rw [this] at h
  unfold near at h
  rw [abs_le]
  have : (0:ℤ) ≤ big (installed g).plan e.j.n := by positivity
  omega

theorem homeBand (H : housed e c) : farBand e.j.s e.x c 0 := by
  have h := (homeMid H)
  unfold farBand
  have : big e.j.s.plan e.j.s.n = big (installed g).plan e.j.n := rfl
  rw [this]
  have : (0:ℤ) ≤ big (installed g).plan e.j.n := by positivity
  push_cast; linarith

section
variable (seed : Seeded) (H : housed e c) (from₀ : (p:Time) ≤ e.stop) (F : Fort e c G p n) (cap : (n:Time) ≤ dusk e)
include seed H from₀ F cap

theorem Fort.ports (X : spot e x) (a : p ≤ m) (b : m ≤ n) : quietPorts (atCol e.j c (center e.j.s + x) m) := by
  have big0 : (0:ℤ) ≤ big (installed g).plan e.j.n := by positivity
  refine quiet seed ((homeMid H).trans (by linarith)) from₀ (Nat.cast_le.mpr a) ((Nat.cast_le.mpr b).trans cap) (fun v pv vm i => ?_) X
  have X' : spot e (i.val - center e.j.s) := by unfold spot; rw [add_sub_cancel]; exact i.2
  have S := F.shape ⌊v⌋₊ (Nat.le_floor pv) ((Nat.floor_le_of_le vm).trans b)
  have eq := atGrid (e:=e) (c:=c) (x:=i.val - center e.j.s) v
  have g1 := S.germ _ X'
  have g2 := S.addr _ X'
  rw [←eq] at g1 g2
  unfold at' at g1 g2
  rw [add_sub_cancel] at g1 g2
  exact ⟨g1,g2⟩

omit from₀ F cap in
theorem Fort.young (_from₀ : (p:Time) ≤ e.stop) (F : Fort e c G p n) (cap : (n:Time) ≤ dusk e) (X : spot e x) (a : p ≤ m) (b : m ≤ n) : ¬(at' e c x m).expired := by
  have S := F.shape m a b
  exact unexpired (i:=⟨_,X⟩) seed (homeBand H) ((Nat.cast_le.mpr b).trans cap) ⟨S.germ x X,S.addr x X⟩

theorem Fort.ok : (home e c G).Ok p n := by
  have B := (duskBudget e).1
  have fin : (n:Time) ≤ byFinish (installed g).plan e.j.n := (cap.trans le_self_add).trans B
  have fine : ∀ v : ℕ, v ≤ n → (v:Time) ≤ byFinish (installed g).plan e.j.n := fun v h => (Nat.cast_le.mpr h).trans fin
  have alive : ∀ x v, spot e x → p ≤ v → v ≤ n → (e.j.data (body e.j c (center e.j.s + x)) (v:ℕ)).kind ≠ .vac := fun x v X a b =>
    ((F.shape v a b).live X).1
  have keep : ∀ x (u v : ℕ), e.j.h (body e.j c (center e.j.s + x)) u = e.j.h (body e.j c (center e.j.s + x)) v →
      at' e c x u = at' e c x v := fun x u v h => congrArg (fun z => (e.j.cell z).2) h
  constructor
  · exact hi_pos
  · have a := (limits e.j.s).2.2.2.2
    rw [hi_eq] at a
    have : e.j.s.low ≤ ((⌈e.j.s.low⌉₊:ℕ):Time) := Nat.le_ceil _
    have := a.trans (mul_le_mul_of_nonneg_left this zero_le)
    exact_mod_cast this
  · intro x X z
    obtain ⟨r,eq,_⟩ := inr_side z
    have := inSpot X z eq
    rwa [eq] at this
  · intro x X
    change spot e x at X
    unfold spot at X; rw [Set.mem_Ico] at X
    have c0 : center e.j.s = (e.j.s.Q:ℤ)/2 := rfl
    change x.natAbs ≤ 3*e.j.s.Q
    omega
  · intro x v X a b w
    have := keep x (v+1) v (not_not.mp w)
    change ((at' e c x (v+1:ℕ)).core.val.age.val = _) ∧ ((at' e c x (v+1:ℕ)).marchWait.val = _) ∧
      (Fourteen.left (at' e c x (v+1:ℕ)).death = _) ∧ (at' e c x (v+1:ℕ)).core.val.dominant = _
    rw [this]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro x v X a b w
    obtain ⟨m,mv,near',same,act⟩ := call e.waiting.1 (homeSafe H X) (fine _ b) (alive x v X (by omega) b.le) w
    have hh : (home e c G).h = hi e.j := rfl
    have am : p ≤ m := by omega
    refine ⟨m,am,mv,near',fun w a b => ?_,fun lay => ?_⟩
    · have := keep x w v (same w a b)
      change ((at' e c x w).core.val.age.val = _) ∧ ((at' e c x w).marchWait.val = _) ∧
        (Fourteen.left (at' e c x w).death = _) ∧ (at' e c x w).core.val.dominant = _
      rw [this]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · have N : Known e c G m := ⟨F.shape m am (by omega),lay,fun _ X => homeSafe H X,fine m (by omega)⟩
      refine N.act X (F.ports seed H from₀ cap X am (by omega)) (F.young seed H from₀ cap X am (by omega)) act
        ((F.shape _ (by omega) b).germ x X) (F.last x m X am (by omega)) (fun z eq => ?_)
      subst z
      obtain ⟨_,_,h,_⟩ := F.stage 0 m (spot0 e) am (by omega)
      rcases h with h|h
      · rw [eq] at h; omega
      · rw [eq] at h; exact h
  · intro x u v X a uv b wu wv
    have := dwell e.waiting.1 (homeSafe H X) (fine _ b) uv (alive x _ X (by omega) (by omega)) wu wv
    have low : e.j.s.low ≤ ((v-u:ℕ):Time) := by
      have eq : (v:Time) = (u:Time)+((v-u:ℕ):Time) := by exact_mod_cast (Nat.add_sub_cancel' uv.le).symm
      rw [eq] at this
      exact le_of_add_le_add_left this
    have : ⌈e.j.s.low⌉₊ ≤ v-u := Nat.ceil_le.mpr low
    change u + ⌈e.j.s.low⌉₊ ≤ v
    omega
  · intro x u X a b
    exact Pressure.busy e.waiting.1 (homeSafe H X) (fine _ b) fun w h k => alive x w X (by omega) (k.trans b)
  · intro x v X a b
    have S := F.shape v a b
    have : (at' e c x v).marchWait.val ≤ 132 := by have := (at' e c x v).marchWait.isLt; have : p₁ = 132 := rfl; omega
    exact ⟨S.wait x X,this⟩
  · intro x v X a b
    exact (F.shape v a b).low x X

end
#print axioms Fort.ok

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
