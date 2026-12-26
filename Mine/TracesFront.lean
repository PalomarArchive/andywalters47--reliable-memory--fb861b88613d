module

public import Mine.TracesOpen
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

/-! One gap. In a band of pitches with links between neighbours, suppose that every member reaches one end of
the band by links during a first stretch. A member is lost only after having been open for a while, and a donor
is not about to be lost. Then every member reaches an end at all later dates. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical

/-- All links from x to the right end, and to the left end. The link m joins the pitches m-1 and m. -/
def right (J : ℤ → ℝ → Prop) (R x : ℤ) (z : ℝ) : Prop := ∀ m, x < m → m ≤ R → J m z
def left (J : ℤ → ℝ → Prop) (L x : ℤ) (z : ℝ) : Prop := ∀ m, L ≤ m → m ≤ x → J m z

/-- The band [L,R): members M, links J, losses D y t w (last call at t, gone at w), switch dates. -/
structure World (L R : ℤ) (h z₀ z₁ : ℝ) (M J : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (Ev : Finset ℝ) :
    Prop where
  pos : 0 < h
  cut : ∀ {m z z'}, L ≤ m → m ≤ R → z₀ ≤ z → z ≤ z' → z' ≤ z₁ → J m z → ¬J m z' →
    ∃ y t w, (y = m ∨ y = m-1) ∧ L ≤ y ∧ y < R ∧ D y t w ∧ z < w ∧ w ≤ z'
  short : ∀ {y t w}, D y t w → t < w ∧ w < t+h ∧ w ∈ Ev ∧ ¬M y w
  held : ∀ {y t w}, D y t w → ∀ z, t-46*h ≤ z → z ≤ t → M y z
  wide : ∀ {y t w}, D y t w → ∀ c, t-46*h ≤ c → c+2*h ≤ t → ∃ o, c ≤ o ∧ o ≤ c+2*h ∧ ¬(J y o ∧ J (y+1) o)
  last : ∀ {y t w}, D y t w → ¬(J y t ∧ J (y+1) t)
  born : ∀ {x E}, L ≤ x → x < R → z₀+20*h ≤ E → E ≤ z₁ → M x E → ¬(∀ z, E-6*h ≤ z → z ≤ E → M x z) →
    ∃ a, a ≤ E ∧ (∀ z, a ≤ z → z ≤ E → M x z) ∧ (∀ u < a, ∃ z, u ≤ z ∧ z < a ∧ ¬M x z) ∧
      ((J x E ∧ (L < x → ∃ u < a, ∀ z, u ≤ z → z ≤ E → M (x-1) z)) ∨
        (J (x+1) E ∧ (x+1 < R → ∃ u < a, ∀ z, u ≤ z → z ≤ E → M (x+1) z)))
  stop : ∀ {y t w}, D y t w → w ≤ z₁
  ends : ∀ {m z}, J m z → M (m-1) z ∧ M m z
  back : ∀ {y o w z}, L ≤ y → y < R → z₀ ≤ o → o ≤ w → w ≤ z → z ≤ z₁ → M y o → ¬M y w → M y z → o+88*h ≤ z
  come : ∀ {x e E}, L ≤ x → x < R → z₀ ≤ e → e ≤ E → E ≤ z₁ → M x E → ¬M x e → ∃ b ∈ Ev, e < b ∧ b ≤ E

variable {L R : ℤ} {h z₀ z₁ : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

/-- The same band read from right to left. -/
theorem World.flip (W : World L R h z₀ z₁ M J D Ev) :
    World (1-R) (1-L) h z₀ z₁ (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) Ev where
  pos := W.pos
  cut := by
    intro m z z' a b c d e f g
    obtain ⟨y,t,w,hy,l,r,hD,i,k⟩ := W.cut (m:=1-m) (by omega) (by omega) c d e f g
    exact ⟨-y,t,w,by omega,by omega,by omega,by simpa using hD,i,k⟩
  short := fun h => W.short h
  held := fun h => W.held h
  wide := by
    intro y t w hD c a b
    obtain ⟨o,p,q,no⟩ := W.wide hD c a b
    refine ⟨o,p,q,fun k => no ⟨?_,?_⟩⟩
    · have := k.2; rwa [show 1-(y+1) = -y by ring] at this
    have := k.1; rwa [show 1-y = -y+1 by ring] at this
  last := by
    intro y t w hD k
    refine W.last hD ⟨?_,?_⟩
    · have := k.2; rwa [show 1-(y+1) = -y by ring] at this
    have := k.1; rwa [show 1-y = -y+1 by ring] at this
  born := by
    intro x E a b c d m no
    obtain ⟨s,sE,run,first,why⟩ := W.born (x:=-x) (by omega) (by omega) c d m no
    refine ⟨s,sE,run,first,?_⟩
    rcases why with ⟨k,g⟩|⟨k,g⟩
    · refine .inr ⟨by rwa [show 1-(x+1) = -x by ring],fun hx => ?_⟩
      obtain ⟨u,us,hu⟩ := g (by omega)
      exact ⟨u,us,fun z p q => by have := hu z p q; rwa [show -x-1 = -(x+1) by ring] at this⟩
    refine .inl ⟨by rwa [show 1-x = -x+1 by ring],fun hx => ?_⟩
    obtain ⟨u,us,hu⟩ := g (by omega)
    exact ⟨u,us,fun z p q => by have := hu z p q; rwa [show -x+1 = -(x-1) by ring] at this⟩
  stop := fun h => W.stop h
  ends := by
    intro m z k
    obtain ⟨a,b⟩ := W.ends k
    exact ⟨by rwa [show -(m-1) = 1-m by ring],by rwa [show 1-m-1 = -m by ring] at a⟩
  back := fun a b c d e f g => W.back (by omega) (by omega) c d e f g
  come := fun a b c d e f g => W.come (by omega) (by omega) c d e f g

/-- The same band from a later date on. -/
theorem World.later (W : World L R h z₀ z₁ M J D Ev) {s : ℝ} (zs : z₀ ≤ s) : World L R h s z₁ M J D Ev where
  pos := W.pos
  cut := fun a b c d e f g => W.cut a b (zs.trans c) d e f g
  short := fun h => W.short h
  held := fun h => W.held h
  wide := fun h => W.wide h
  last := fun h => W.last h
  born := fun a b c d e f => W.born a b ((add_le_add_left zs _).trans c) d e f
  stop := fun h => W.stop h
  ends := fun h => W.ends h
  back := fun a b c d e f g => W.back a b (zs.trans c) d e f g
  come := fun a b c d e f g => W.come a b (zs.trans c) d e f g

theorem flip_right {x : ℤ} {z : ℝ} : right (fun m => J (1-m)) (1-L) (-x) z ↔ left J L x z := by
  constructor
  · intro g m a b
    have := g (1-m) (by omega) (by omega)
    simpa using this
  intro g m a b
  exact g (1-m) (by omega) (by omega)

theorem flip_left {x : ℤ} {z : ℝ} : left (fun m => J (1-m)) (1-R) (-x) z ↔ right J R x z := by
  constructor
  · intro g m a b
    have := g (1-m) (by omega) (by omega)
    simpa using this
  intro g m a b
  exact g (1-m) (by omega) (by omega)

/-- Before its last call a lost member reached the same end for n dwells. -/
def Fixed (J : ℤ → ℝ → Prop) (L R : ℤ) (n h : ℝ) (y : ℤ) (t : ℝ) : Prop :=
  (∀ z, t-n*h ≤ z → z ≤ t → right J R y z) ∨ (∀ z, t-n*h ≤ z → z ≤ t → left J L y z)

section
variable (W : World L R h z₀ z₁ M J D Ev)
include W

/-- Of two losses close in time, the left one did not reach the right end. -/
theorem World.not_right {y₁ y₂ : ℤ} {t₁ t₂ w₂ : ℝ} (lt : y₁ < y₂) (hi : y₂ < R)
    (d₂ : D y₂ t₂ w₂) (a : t₁ ≤ t₂+7*h) (b : t₂ ≤ t₁+7*h)
    (g : ∀ z, t₁-10*h ≤ z → z ≤ t₁ → right J R y₁ z) : False := by
  have pos := W.pos
  obtain ⟨o,p,q,no⟩ := W.wide d₂ (min t₁ t₂-2*h) (by
    have := min_le_left t₁ t₂; have : t₂-7*h ≤ min t₁ t₂ := le_min (by linarith) (by linarith)
    linarith) (by have := min_le_right t₁ t₂; linarith)
  have l : t₁-7*h ≤ min t₁ t₂ := le_min (by linarith) (by linarith)
  have r := min_le_left t₁ t₂
  have := g o (by linarith) (by linarith)
  exact no ⟨this _ (by omega) (by omega),this _ (by omega) (by omega)⟩

theorem World.not_left {y₁ y₂ : ℤ} {t₁ w₁ t₂ : ℝ} (lt : y₁ < y₂) (lo : L ≤ y₁)
    (d₁ : D y₁ t₁ w₁) (a : t₁ ≤ t₂+7*h) (b : t₂ ≤ t₁+7*h)
    (g : ∀ z, t₂-10*h ≤ z → z ≤ t₂ → left J L y₂ z) : False := by
  have pos := W.pos
  obtain ⟨o,p,q,no⟩ := W.wide d₁ (min t₁ t₂-2*h) (by
    have : t₁-7*h ≤ min t₁ t₂ := le_min (by linarith) (by linarith)
    linarith) (by have := min_le_left t₁ t₂; linarith)
  have l : t₂-7*h ≤ min t₁ t₂ := le_min (by linarith) (by linarith)
  have r := min_le_right t₁ t₂
  have := g o (by linarith) (by linarith)
  exact no ⟨this _ (by omega) (by omega),this _ (by omega) (by omega)⟩

/-- A chain that breaks loses one of its members. -/
theorem World.break_right {x : ℤ} {z z' : ℝ} (lx : L ≤ x) (a : z₀ ≤ z) (b : z ≤ z') (c : z' ≤ z₁)
    (stay : ∀ u, z ≤ u → u ≤ z' → M x u) {m : ℤ} (xm : x < m) (mR : m ≤ R) (g : J m z) (no : ¬J m z') :
    ∃ y t w, (y = m ∨ y = m-1) ∧ x < y ∧ y < R ∧ D y t w ∧ z < w ∧ w ≤ z' := by
  obtain ⟨y,t,w,hy,ly,yR,d,zw,wz⟩ := W.cut (by omega) mR a b c g no
  refine ⟨y,t,w,hy,?_,yR,d,zw,wz⟩
  have : y ≠ x := by rintro rfl; exact (W.short d).2.2.2 (stay w zw.le wz)
  omega

theorem World.break_left {x : ℤ} {z z' : ℝ} (xR : x < R) (a : z₀ ≤ z) (b : z ≤ z') (c : z' ≤ z₁)
    (stay : ∀ u, z ≤ u → u ≤ z' → M x u) {m : ℤ} (Lm : L ≤ m) (mx : m ≤ x) (g : J m z) (no : ¬J m z') :
    ∃ y t w, (y = m ∨ y = m-1) ∧ L ≤ y ∧ y < x ∧ D y t w ∧ z < w ∧ w ≤ z' := by
  obtain ⟨y,t,w,hy,ly,yR,d,zw,wz⟩ := W.cut Lm (by omega) a b c g no
  refine ⟨y,t,w,hy,ly,?_,d,zw,wz⟩
  have : y ≠ x := by rintro rfl; exact (W.short d).2.2.2 (stay w zw.le wz)
  omega

/-- The step, for a pitch that reaches the right end at the start of the stretch. -/
theorem World.hold_right {x : ℤ} {s E : ℝ} (lx : L ≤ x) (xR : x < R) (low : z₀ ≤ s-2*h) (sE : s < E)
    (len : E ≤ s+4*h) (top : E ≤ z₁) (stay : ∀ z, s-2*h ≤ z → z ≤ E → M x z)
    (good : ∀ z, s-2*h ≤ z → z < E → right J R x z ∨ left J L x z)
    (fix : ∀ {y t w}, L ≤ y → y < R → D y t w → s-2*h < w → w ≤ E → Fixed J L R 10 h y t)
    (start : right J R x s) :
    (∀ z, s ≤ z → z ≤ E → right J R x z) ∨ (∀ z, s ≤ z → z ≤ E → left J L x z) := by
  have pos := W.pos
  by_cases all : ∀ z, s ≤ z → z ≤ E → right J R x z
  · exact .inl all
  right
  push Not at all
  obtain ⟨z,sz,zE,no⟩ := all
  unfold right at no
  push Not at no
  obtain ⟨m,xm,mR,no⟩ := no
  obtain ⟨y₀,t₀,w₀,-,xy₀,yR₀,d₀,sw₀,wz₀⟩ := W.break_right lx (by linarith) sz (by linarith)
    (fun u p q => stay u (by linarith) (by linarith)) xm mR (start m xm mR) no
  -- a loss on the right that reached the left end
  by_cases some₁ : ∃ y t w, x < y ∧ y < R ∧ D y t w ∧ s < w ∧ w ≤ E ∧
      ∀ z, t-10*h ≤ z → z ≤ t → left J L y z
  · obtain ⟨y,t,w,xy,yR,d,sw,wE,g⟩ := some₁
    obtain ⟨tw,wt,-,-⟩ := W.short d
    intro z sz zE
    by_cases zt : z ≤ t
    · exact fun m a b => g z (by linarith) zt m a (by omega)
    push Not at zt
    intro m Lm mx
    by_contra no
    have ts : s-2*h ≤ t := by linarith
    obtain ⟨y',t',w',-,ly,yx,d',a,b⟩ := W.break_left xR (by linarith) zt.le (by linarith)
      (fun u p q => stay u (by linarith) (by linarith)) Lm mx (g t (by linarith) le_rfl m Lm (by omega)) no
    obtain ⟨tw',wt',-,-⟩ := W.short d'
    exact W.not_left (yx.trans xy) ly d' (by linarith) (by linarith) g
  have rights {y t w} (xy : x < y) (yR : y < R) (d : D y t w) (sw : s < w) (wE : w ≤ E) :
      ∀ z, t-10*h ≤ z → z ≤ t → right J R y z := by
    rcases fix (by omega) yR d (by linarith) wE with g|g
    · exact g
    exact absurd ⟨y,t,w,xy,yR,d,sw,wE,g⟩ some₁
  have g₀ := rights xy₀ yR₀ d₀ sw₀ (by linarith)
  obtain ⟨tw₀,wt₀,-,-⟩ := W.short d₀
  have cut₀ : ¬J y₀ t₀ := fun k => W.last d₀ ⟨k,g₀ t₀ (by linarith) le_rfl _ (by omega) (by omega)⟩
  have gap {y t w} (ye : y = y₀ ∨ y = y₀-1) (xy : x < y) (d : D y t w) (w₀' : w ≤ t₀)
      (lo : t₀-46*h ≤ w) : y = y₀-1 := by
    refine ye.resolve_left ?_
    rintro rfl
    exact (W.short d).2.2.2 (W.held d₀ w lo w₀')
  have before : t₀ < s := by
    by_contra! late
    obtain ⟨y,t,w,ye,xy,yR,d,a,b⟩ := W.break_right lx (by linarith) late (by linarith)
      (fun u p q => stay u (by linarith) (by linarith)) xy₀ yR₀.le (start _ xy₀ yR₀.le) cut₀
    have := gap ye xy d b (by linarith)
    obtain ⟨tw,wt,-,-⟩ := W.short d
    exact W.not_right (by omega) yR₀ d₀ (by linarith) (by linarith) (rights xy yR d a (by linarith))
  have base : left J L x t₀ := by
    rcases good t₀ (by linarith) (by linarith) with g|g
    · exact absurd (g _ xy₀ yR₀.le) cut₀
    exact g
  intro z sz zE m Lm mx
  by_contra no
  obtain ⟨y,t,w,-,ly,yx,d,a,b⟩ := W.break_left xR (by linarith) (before.le.trans sz) (by linarith)
    (fun u p q => stay u (by linarith) (by linarith)) Lm mx (base m Lm mx) no
  obtain ⟨tw,wt,-,-⟩ := W.short d
  have near {y' t' w'} (d' : D y' t' w') (p : s-2*h < w') (q : w' ≤ E) (r : L ≤ y') (k : y < y') (k' : y' < y₀) :
      False := by
    obtain ⟨tw',wt',-,-⟩ := W.short d'
    rcases fix r (by omega) d' p q with g|g
    · exact W.not_right k' yR₀ d₀ (by linarith) (by linarith) g
    exact W.not_left k ly d (by linarith) (by linarith) g
  have g : ∀ z, t-10*h ≤ z → z ≤ t → left J L y z := by
    rcases fix ly (by omega) d (by linarith) (by linarith) with g|g
    · exact (W.not_right (yx.trans xy₀) yR₀ d₀ (by linarith) (by linarith) g).elim
    exact g
  have cut : ¬J (y+1) t := fun k => W.last d ⟨g t (by linarith) le_rfl _ (by omega) (by omega),k⟩
  rcases le_or_gt t₀ t with late|early
  · obtain ⟨y',t',w',ye,ly',yx',d',a',b'⟩ := W.break_left xR (by linarith) late (by linarith)
      (fun u p q => stay u (by linarith) (by linarith)) (m:=y+1) (by omega) (by omega)
      (base _ (by omega) (by omega)) cut
    rcases ye with rfl|ye
    · exact near d' (by linarith) (by linarith) ly' (by omega) (by omega)
    have eq : y' = y := by omega
    subst eq
    refine (W.short d').2.2.2 (W.held d w' (by linarith) b')
  have reach : right J R x t := by
    rcases good t (by linarith) (by linarith) with g'|g'
    · exact g'
    exact absurd (g' _ (by omega) (by omega)) cut
  obtain ⟨y',t',w',ye,xy',yR',d',a',b'⟩ := W.break_right lx (by linarith) early.le (by linarith)
    (fun u p q => stay u (by linarith) (by linarith)) xy₀ yR₀.le (reach _ xy₀ yR₀.le) cut₀
  have := gap ye xy' d' b' (by linarith)
  exact near d' (by linarith) (by linarith) (by omega) (by omega) (by omega)

/-- Over four dwells a member keeps one end that it reaches. -/
theorem World.hold {x : ℤ} {s E : ℝ} (lx : L ≤ x) (xR : x < R) (low : z₀ ≤ s-2*h) (sE : s < E)
    (len : E ≤ s+4*h) (top : E ≤ z₁) (stay : ∀ z, s-2*h ≤ z → z ≤ E → M x z)
    (good : ∀ z, s-2*h ≤ z → z < E → right J R x z ∨ left J L x z)
    (fix : ∀ {y t w}, L ≤ y → y < R → D y t w → s-2*h < w → w ≤ E → Fixed J L R 10 h y t) :
    (∀ z, s ≤ z → z ≤ E → right J R x z) ∨ (∀ z, s ≤ z → z ≤ E → left J L x z) := by
  have pos := W.pos
  rcases good s (by linarith) sE with g|g
  · exact W.hold_right lx xR low sE len top stay good fix g
  have := W.flip.hold_right (x:=-x) (by omega) (by omega) low sE len top
    (fun z a b => by simpa using stay z a b)
    (fun z a b => (good z a b).symm.imp flip_right.mpr flip_left.mpr)
    (fun {y t w} a b d p q => by
      rcases fix (y:=-y) (by omega) (by omega) d p q with g|g
      · right; intro z u v
        have := flip_left.mpr (g z u v)
        simpa using this
      left; intro z u v
      have := flip_right.mpr (g z u v)
      simpa using this)
    (flip_right.mpr g)
  rcases this with g|g
  · exact .inr fun z a b => flip_right.mp (g z a b)
  exact .inl fun z a b => flip_left.mp (g z a b)

/-- A lost member reached the same end over 44 dwells, once every member reaches an end. -/
theorem World.fixed {y : ℤ} {t w : ℝ} (ly : L ≤ y) (yR : y < R) (d : D y t w) (N : ℕ) (hN : N ≤ 20)
    (low : z₀+(2*N+6)*h ≤ t) (top : t ≤ z₁)
    (good : ∀ z, z₀ ≤ z → z ≤ t → M y z → right J R y z ∨ left J L y z)
    (fix : ∀ {y' t' w'}, L ≤ y' → y' < R → D y' t' w' → w' ≤ t → z₀ < w' → Fixed J L R 10 h y' t') :
    Fixed J L R (2*N+4) h y t := by
  have pos := W.pos
  have cap : (N:ℝ) ≤ 20 := by exact_mod_cast hN
  have piece (n : ℕ) (nN : n ≤ N) :
      (∀ z, t-(2*n+4)*h ≤ z → z ≤ t-2*n*h → right J R y z) ∨
        (∀ z, t-(2*n+4)*h ≤ z → z ≤ t-2*n*h → left J L y z) := by
    have nN' : (n:ℝ) ≤ N := by exact_mod_cast nN
    have n₀ : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have a : (n:ℝ)*h ≤ N*h := mul_le_mul_of_nonneg_right nN' pos.le
    have b : (N:ℝ)*h ≤ 20*h := mul_le_mul_of_nonneg_right cap pos.le
    have c : 0 ≤ (n:ℝ)*h := mul_nonneg n₀ pos.le
    refine W.hold ly yR (s:=t-(2*n+4)*h) (E:=t-2*n*h) (by linarith) (by linarith) (by linarith) (by linarith)
      (fun z p q => W.held d z (by linarith) (by linarith))
      (fun z p q => good z (by linarith) (by linarith) (W.held d z (by linarith) (by linarith))) ?_
    exact fun a' b' d' p q => fix a' b' d' (by linarith) (by linarith)
  have main (n : ℕ) (nN : n ≤ N) : Fixed J L R (2*n+4) h y t := by
    induction n with
    | zero =>
      have := piece 0 (Nat.zero_le _)
      simpa [Fixed] using this
    | succ n ih =>
      have old := ih (by omega)
      have new := piece (n+1) nN
      have nN' : ((n+1:ℕ):ℝ) ≤ N := by exact_mod_cast nN
      have a : ((n+1:ℕ):ℝ)*h ≤ N*h := mul_le_mul_of_nonneg_right nN' pos.le
      have b : (N:ℝ)*h ≤ 20*h := mul_le_mul_of_nonneg_right cap pos.le
      have c : 0 ≤ (n:ℝ)*h := mul_nonneg (Nat.cast_nonneg n) pos.le
      push_cast at a new ⊢
      obtain ⟨o,p,q,no⟩ := W.wide d (t-(2*n+4)*h) (by linarith) (by linarith)
      have both : ¬(right J R y o ∧ left J L y o) := fun k =>
        no ⟨k.2 y ly le_rfl,k.1 (y+1) (by omega) (by omega)⟩
      rcases old with g|g <;> rcases new with g'|g'
      · left; intro z u v
        rcases le_total z (t-2*(n+1)*h) with k|k
        · exact g' z u k
        exact g z (by linarith) v
      · exact (both ⟨g o p (by linarith),g' o (by linarith) (by linarith)⟩).elim
      · exact (both ⟨g' o (by linarith) (by linarith),g o p (by linarith)⟩).elim
      right; intro z u v
      rcases le_total z (t-2*(n+1)*h) with k|k
      · exact g' z u k
      exact g z (by linarith) v
  exact main N le_rfl

omit W in
theorem fewer {s w E : ℝ} (sw : s < w) (we : w ∈ Ev) (wE : w ≤ E) :
    (Ev.filter (· ≤ s)).card < (Ev.filter (· ≤ E)).card := by
  refine Finset.card_lt_card ⟨fun x hx => ?_,fun sub => ?_⟩
  · obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨a,b.trans (sw.le.trans wE)⟩
  exact absurd (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨we,wE⟩))).2 (not_le.mpr sw)

/-- At a switch date: every member reaches an end if that was so before. -/
theorem World.at_event {E : ℝ} (low : z₀+20*h ≤ E) (top : E ≤ z₁)
    (good : ∀ z, z₀ ≤ z → z < E → ∀ x, L ≤ x → x < R → M x z → right J R x z ∨ left J L x z)
    (fix : ∀ {y t w}, L ≤ y → y < R → D y t w → z₀ < w → w ≤ E → Fixed J L R 10 h y t) :
    ∀ x, L ≤ x → x < R → M x E → right J R x E ∨ left J L x E := by
  have pos := W.pos
  have old (x) (lx : L ≤ x) (xR : x < R) (run : ∀ z, E-6*h ≤ z → z ≤ E → M x z) :
      right J R x E ∨ left J L x E := by
    have := W.hold lx xR (s:=E-4*h) (E:=E) (by linarith) (by linarith) (by linarith) top
      (fun z a b => run z (by linarith) b)
      (fun z a b => good z (by linarith) b x lx xR (run z (by linarith) b.le))
      (fun a b d p q => fix a b d (by linarith) q)
    exact this.imp (fun g => g E (by linarith) le_rfl) (fun g => g E (by linarith) le_rfl)
  by_contra! bad
  obtain ⟨x₀,l₀,r₀,m₀,b₀⟩ := bad
  let B : Finset ℤ := (Finset.Ico L R).filter (fun x => M x E ∧ ¬right J R x E ∧ ¬left J L x E)
  have inB {x} : x ∈ B ↔ (L ≤ x ∧ x < R) ∧ M x E ∧ ¬right J R x E ∧ ¬left J L x E := by
    simp only [B,Finset.mem_filter,Finset.mem_Ico]
  have birth (x : ℤ) : ∃ a, x ∈ B → a ≤ E ∧ (∀ z, a ≤ z → z ≤ E → M x z) ∧
      (∀ u < a, ∃ z, u ≤ z ∧ z < a ∧ ¬M x z) ∧
      ((J x E ∧ (L < x → ∃ u < a, ∀ z, u ≤ z → z ≤ E → M (x-1) z)) ∨
        (J (x+1) E ∧ (x+1 < R → ∃ u < a, ∀ z, u ≤ z → z ≤ E → M (x+1) z))) := by
    by_cases h' : x ∈ B
    · obtain ⟨⟨l,r⟩,m,nr,nl⟩ := inB.mp h'
      obtain ⟨a,ha⟩ := W.born l r low top m (fun run => (old x l r run).elim nr nl)
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun k => absurd k h'⟩
  choose A hA using birth
  obtain ⟨x,hx,least⟩ := Finset.exists_min_image B A ⟨x₀,inB.mpr ⟨⟨l₀,r₀⟩,m₀,b₀⟩⟩
  obtain ⟨⟨l,r⟩,m,nr,nl⟩ := inB.mp hx
  obtain ⟨aE,run,first,why⟩ := hA x hx
  have early {y : ℤ} {u : ℝ} (hy : y ∈ B) (ua : u < A x) (g : ∀ z, u ≤ z → z ≤ E → M y z) : False := by
    obtain ⟨aE',-,first',-⟩ := hA y hy
    obtain ⟨z,p,q,no⟩ := first' u (ua.trans_le (least y hy))
    exact no (g z p (q.le.trans aE'))
  rcases why with ⟨k,g⟩|⟨k,g⟩
  · by_cases ends : L < x
    · obtain ⟨u,ua,hu⟩ := g ends
      have my := hu E (ua.le.trans aE) le_rfl
      by_cases hy : x-1 ∈ B
      · exact early hy ua hu
      have : right J R (x-1) E ∨ left J L (x-1) E := by
        by_contra! no
        exact hy (inB.mpr ⟨⟨by omega,by omega⟩,my,no⟩)
      rcases this with c|c
      · exact nr fun n p q => c n (by omega) q
      refine nl fun n p q => ?_
      rcases eq_or_lt_of_le q with rfl|q
      · exact k
      exact c n p (by omega)
    refine nl fun n p q => ?_
    obtain rfl : n = x := by omega
    exact k
  by_cases ends : x+1 < R
  · obtain ⟨u,ua,hu⟩ := g ends
    have my := hu E (ua.le.trans aE) le_rfl
    by_cases hy : x+1 ∈ B
    · exact early hy ua hu
    have : right J R (x+1) E ∨ left J L (x+1) E := by
      by_contra! no
      exact hy (inB.mpr ⟨⟨by omega,by omega⟩,my,no⟩)
    rcases this with c|c
    · refine nr fun n p q => ?_
      rcases eq_or_lt_of_le (show x+1 ≤ n by omega) with rfl|p
      · exact k
      exact c n p q
    exact nl fun n p q => c n p (by omega)
  refine nr fun n p q => ?_
  obtain rfl : n = x+1 := by omega
  exact k

/-- Every member reaches an end at every date, and a lost one reached the same end for a while. -/
theorem World.whole
    (good₀ : ∀ z, z₀ ≤ z → z ≤ z₀+50*h → ∀ x, L ≤ x → x < R → M x z → right J R x z ∨ left J L x z)
    (fix₀ : ∀ {y t w}, L ≤ y → y < R → D y t w → z₀ < w → w ≤ z₀+50*h → Fixed J L R 10 h y t) :
    ∀ E, z₀ ≤ E → E ≤ z₁ → (∀ x, L ≤ x → x < R → M x E → right J R x E ∨ left J L x E) ∧
      ∀ y w, L ≤ y → y < R → D y E w → z₀ < w → Fixed J L R 10 h y E := by
  have pos := W.pos
  have main : ∀ n, ∀ E, (Ev.filter (· ≤ E)).card = n → z₀ ≤ E → E ≤ z₁ →
      (∀ x, L ≤ x → x < R → M x E → right J R x E ∨ left J L x E) ∧
        ∀ y w, L ≤ y → y < R → D y E w → z₀ < w → Fixed J L R 10 h y E := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    have good (E) (hE : (Ev.filter (· ≤ E)).card ≤ n) (lo : z₀ ≤ E) (hi : E ≤ z₁) :
        ∀ x, L ≤ x → x < R → M x E → right J R x E ∨ left J L x E := by
      by_cases early : E ≤ z₀+50*h
      · exact good₀ E lo early
      push Not at early
      obtain ⟨e,ze,eE,ge,quiet⟩ : ∃ e, z₀ ≤ e ∧ e ≤ E ∧
          (∀ x, L ≤ x → x < R → M x e → right J R x e ∨ left J L x e) ∧ ∀ b ∈ Ev, e < b → ¬b ≤ E := by
        let F := Ev.filter (fun b => z₀+50*h < b ∧ b ≤ E)
        rcases F.eq_empty_or_nonempty with none|some₁
        · refine ⟨z₀+50*h,by linarith,early.le,good₀ _ (by linarith) le_rfl,fun b hb lt le => ?_⟩
          have : b ∈ F := Finset.mem_filter.mpr ⟨hb,lt,le⟩
          rw [none] at this
          exact absurd this (Finset.notMem_empty _)
        obtain ⟨e,he,top⟩ := Finset.exists_max_image F id some₁
        obtain ⟨ev,e₀,eE⟩ := Finset.mem_filter.mp he
        refine ⟨e,by linarith,eE,?_,fun b hb lt le => ?_⟩
        · refine W.at_event (by linarith) (eE.trans hi) (fun z a b => ?_) (fun {y t w} a b d p q => ?_)
          · exact (ih _ ((fewer b ev eE).trans_le hE) z rfl a (b.le.trans (eE.trans hi))).1
          rcases le_or_gt w (z₀+50*h) with k|k
          · exact fix₀ a b d p k
          obtain ⟨tw,wt,wv,-⟩ := W.short d
          exact (ih _ ((fewer tw wv (q.trans eE)).trans_le hE) t rfl (by linarith) (by linarith)).2 y w a b d p
        exact absurd (top b (Finset.mem_filter.mpr ⟨hb,e₀.trans lt,le⟩)) (not_le.mpr lt)
      intro x lx xR m
      have me : M x e := by
        by_contra no
        obtain ⟨b,hb,p,q⟩ := W.come lx xR ze eE hi m no
        exact quiet b hb p q
      have stay {m : ℤ} (a : L ≤ m) (b : m ≤ R) (g : J m e) : J m E := by
        by_contra no
        obtain ⟨y,t,w,-,-,-,d,p,q⟩ := W.cut a b ze eE hi g no
        exact quiet w (W.short d).2.2.1 p q
      exact (ge x lx xR me).imp (fun g m a b => stay (by omega) b (g m a b))
        (fun g m a b => stay a (by omega) (g m a b))
    intro E hE lo hi
    refine ⟨good E hE.le lo hi,fun y w ly yR d zw => ?_⟩
    rcases le_or_gt w (z₀+50*h) with k|k
    · exact fix₀ ly yR d zw k
    obtain ⟨tw,wt,-,-⟩ := W.short d
    have mono {z : ℝ} (zE : z ≤ E) : (Ev.filter (· ≤ z)).card ≤ n := hE ▸ Finset.card_le_card (fun x hx => by
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨a,b.trans zE⟩)
    have := W.fixed ly yR d 3 (by norm_num) (by push_cast; linarith) hi
      (fun z a b m => good z (mono b) a (b.trans hi) y ly yR m) (fun {y' t' w'} a b d' p q => by
        rcases le_or_gt w' (z₀+50*h) with k|k
        · exact fix₀ a b d' q k
        obtain ⟨tw',wt',wv,-⟩ := W.short d'
        exact (ih _ (hE ▸ fewer tw' wv p) t' rfl (by linarith) (by linarith)).2 y' w' a b d' q)
    norm_num at this
    exact this
  exact fun E lo hi => main _ E rfl lo hi

/-- A lost member reached one end throughout the 44 dwells before its last call. -/
theorem World.backed
    (good₀ : ∀ z, z₀ ≤ z → z ≤ z₀+50*h → ∀ x, L ≤ x → x < R → M x z → right J R x z ∨ left J L x z)
    (fix₀ : ∀ {y t w}, L ≤ y → y < R → D y t w → z₀ < w → w ≤ z₀+50*h → Fixed J L R 10 h y t)
    {y : ℤ} {t w : ℝ} (ly : L ≤ y) (yR : y < R) (d : D y t w) (low : z₀+46*h ≤ t) (top : t ≤ z₁) :
    Fixed J L R 44 h y t := by
  have pos := W.pos
  have all := W.whole good₀ fix₀
  have := W.fixed ly yR d 20 le_rfl (by push_cast; linarith) top
    (fun z a b m => (all z a (b.trans top)).1 y ly yR m) (fun {y' t' w'} a b d' p q => by
      rcases le_or_gt w' (z₀+50*h) with k|k
      · exact fix₀ a b d' q k
      obtain ⟨tw',wt',-,-⟩ := W.short d'
      exact (all t' (by linarith) (by linarith)).2 y' w' a b d' q)
  norm_num at this
  exact this

/-- A pitch about to be lost does not turn from one end to the other: the pitch whose loss frees one side
was itself open shortly before, so a pitch of the other side would have been lost and refilled in 13 dwells. -/
theorem World.no_turn {y : ℤ} {t a b : ℝ} (ly : L ≤ y) (yR : y < R) (low : z₀+13*h ≤ t) (top : t ≤ z₁)
    (stay : ∀ z, t-13*h ≤ z → z ≤ t → M y z)
    (good : ∀ z, t-13*h ≤ z → z ≤ t → right J R y z ∨ left J L y z)
    (ta : t-10*h ≤ a) (ab : a ≤ b) (bt : b ≤ t) (no : ¬right J R y a) (no' : ¬left J L y b) : False := by
  have pos := W.pos
  have la : left J L y a := (good a (by linarith) (by linarith)).resolve_left no
  have rb : right J R y b := (good b (by linarith) bt).resolve_right no'
  have breaks {z : ℝ} (az : a ≤ z) (zb : z ≤ b) (gone : ¬left J L y z) :
      ∃ y₂ t₂ w₂, L ≤ y₂ ∧ y₂ < y ∧ D y₂ t₂ w₂ ∧ a < w₂ ∧ w₂ ≤ z := by
    unfold left at gone
    push Not at gone
    obtain ⟨m,lm,my,gone⟩ := gone
    obtain ⟨y₂,t₂,w₂,-,l₂,h₂,d₂,p,q⟩ := W.break_left yR (by linarith) az (by linarith)
      (fun u p q => stay u (by linarith) (by linarith)) lm my (la m lm my) gone
    exact ⟨y₂,t₂,w₂,l₂,h₂,d₂,p,q⟩
  let F := Ev.filter fun w => ∃ y₂ t₂, L ≤ y₂ ∧ y₂ < y ∧ D y₂ t₂ w ∧ a < w ∧ w ≤ b
  have some₁ : F.Nonempty := by
    obtain ⟨y₂,t₂,w₂,l₂,h₂,d₂,p,q⟩ := breaks ab le_rfl no'
    exact ⟨w₂,Finset.mem_filter.mpr ⟨(W.short d₂).2.2.1,y₂,t₂,l₂,h₂,d₂,p,q⟩⟩
  obtain ⟨w₂,hw₂,least⟩ := Finset.exists_min_image F id some₁
  obtain ⟨-,y₂,t₂,l₂,h₂,d₂,aw₂,wb₂⟩ := Finset.mem_filter.mp hw₂
  obtain ⟨tw₂,wt₂,-,-⟩ := W.short d₂
  obtain ⟨o,p,q,open₂⟩ := W.wide d₂ (t₂-2*h) (by linarith) (by linarith)
  have oa : o < a := by
    by_contra! ao
    refine open₂ ?_
    have whole : left J L y o := by
      by_contra gone
      obtain ⟨y₃,t₃,w₃,l₃,h₃,d₃,p₃,q₃⟩ := breaks ao (by linarith) gone
      have := least w₃ (Finset.mem_filter.mpr ⟨(W.short d₃).2.2.1,y₃,t₃,l₃,h₃,d₃,p₃,by linarith⟩)
      simp only [id] at this
      linarith
    exact ⟨whole _ l₂ h₂.le,whole _ (by omega) (by omega)⟩
  have ro : right J R y o := by
    refine (good o (by linarith) (by linarith)).resolve_right fun g => open₂ ⟨g _ l₂ h₂.le,g _ (by omega) (by omega)⟩
  unfold right at no
  push Not at no
  obtain ⟨m,ym,mR,no⟩ := no
  obtain ⟨y₁,t₁,w₁,-,h₁,l₁,d₁,p₁,q₁⟩ := W.break_right ly (by linarith) oa.le (by linarith)
    (fun u p q => stay u (by linarith) (by linarith)) ym mR (ro m ym mR) no
  have := W.back (by omega) l₁ (by linarith) p₁.le (q₁.trans ab) (by linarith) (W.ends (ro y₁ h₁ l₁.le)).2
    (W.short d₁).2.2.2 (W.ends (rb y₁ h₁ l₁.le)).2
  linarith

/-- If a lost pitch reached an end at every date of its last 13 dwells, it was one end for the last ten. -/
theorem World.steady {y : ℤ} {t w : ℝ} (ly : L ≤ y) (yR : y < R) (d : D y t w) (low : z₀+13*h ≤ t)
    (top : t ≤ z₁) (good : ∀ z, t-13*h ≤ z → z ≤ t → right J R y z ∨ left J L y z) : Fixed J L R 10 h y t := by
  have pos := W.pos
  have stay (z) (a : t-13*h ≤ z) (b : z ≤ t) : M y z := W.held d z (by linarith) b
  by_contra no
  unfold Fixed at no
  push Not at no
  obtain ⟨⟨a,ta,at',na⟩,b,tb,bt,nb⟩ := no
  rcases le_total a b with ab|ba
  · exact W.no_turn ly yR low top stay good ta ab bt na nb
  refine W.flip.no_turn (y:=-y) (by omega) (by omega) low top (fun z a b => by simpa using stay z a b)
    (fun z a b => (good z a b).symm.imp flip_right.mpr flip_left.mpr) tb ba at'
    (fun g => nb (flip_right.mp g)) (fun g => na (flip_left.mp g))

/-- `backed` from the reach alone. -/
theorem World.backed_of_reach
    (good₀ : ∀ z, z₀ ≤ z → z ≤ z₀+65*h → ∀ x, L ≤ x → x < R → M x z → right J R x z ∨ left J L x z)
    {y : ℤ} {t w : ℝ} (ly : L ≤ y) (yR : y < R) (d : D y t w) (low : z₀+61*h ≤ t) (top : t ≤ z₁) :
    Fixed J L R 44 h y t := by
  have pos := W.pos
  refine (W.later (s:=z₀+15*h) (by linarith)).backed (fun z a b => good₀ z (by linarith) (by linarith))
    (fun {y' t' w'} a b d' p q => ?_) ly yR d (by linarith) top
  obtain ⟨tw,wt,-,-⟩ := W.short d'
  have := W.stop d'
  exact W.steady a b d' (by linarith) (by linarith) (fun z p' q' => good₀ z (by linarith) (by linarith) y' a b
    (W.held d' z (by linarith) q'))
end
end Gacs.Paper.Frontier.Front
#print axioms Gacs.Paper.Frontier.Front.World.backed_of_reach
