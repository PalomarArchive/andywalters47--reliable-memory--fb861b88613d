module

public import Middle22.OrphanFront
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

/-! The loss of a refill at the full load costs an old member. Its donor carries a load itself, so it is marked by the
child within two dwells of the birth, cannot give again, and is lost within 268 dwells unless the hole closes; a hole that closes in that time stays
closed. So the losses run down the chain of donors to a member that was never away. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s₀ s E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

/-- Every stay from s on is tied through to one end. -/
def Ties (L R : ℤ) (s E : ℝ) (M J : ℤ → ℝ → Prop) : Prop :=
  ∀ {n y z}, L ≤ n → n < R → s ≤ y → y ≤ z → z ≤ E → (∀ u, y ≤ u → u ≤ z → M n u) →
    (∀ u, y ≤ u → u ≤ z → right J R n u) ∨ ∀ u, y ≤ u → u ≤ z → left J L n u

/-- What both directions share. Loads A and births: B n b, pitch n was born at b from its left neighbour, C n b
from its right neighbour. -/
structure Core (L R : ℤ) (h s E : ℝ) (M J : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (A : ℤ → ℝ → ℕ)
    (B C : ℤ → ℝ → Prop) : Prop where
  band : ∀ {n t w}, D n t w → L ≤ n ∧ n < R
  stay : ∀ {n t w}, D n t w → ∀ u, t ≤ u → u < w → M n u
  gone : ∀ {n y z}, L ≤ n → n < R → s ≤ y → y ≤ z → z ≤ E → M n y → ¬M n z →
    ∃ t w, D n t w ∧ y < w ∧ w ≤ z ∧ ∀ u, y ≤ u → u < w → M n u
  born : ∀ {n o z}, L ≤ n → n < R → s ≤ o → o ≤ z → z ≤ E → ¬M n o → M n z →
    ∃ b, o < b ∧ b ≤ z ∧ (∀ u, b ≤ u → u ≤ z → M n u) ∧ (∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y) ∧ (B n b ∨ C n b)
  cap : ∀ n z, A n z ≤ 43
  /-- the load of a refill never changes -/
  same : ∀ {n o y z}, L ≤ n → n < R → s ≤ o → o < y → y ≤ z → z ≤ E → ¬M n o → (∀ u, y ≤ u → u ≤ z → M n u) →
    A n y = A n z
  /-- a refill is lost at the full load, or saw a neighbour of higher load at a covered call shortly before -/
  cause : ∀ {n o t w}, D n t w → s ≤ o → o < w → w ≤ E → ¬M n o → A n t = 43 ∨ ∃ i, o < i ∧ i ≤ t ∧ t ≤ i+531*h ∧
    (∀ u, i ≤ u → u ≤ t → M n u) ∧ J n i ∧ J (n+1) i ∧ (A n t < A (n-1) i ∨ A n t < A (n+1) i)

/-- A member away at o is not lost before 255 dwells. -/
structure Slow (h s : ℝ) (M : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) : Prop where
  late : ∀ {n o t w}, s ≤ o → o < w → D n t w → ¬M n o → o+255*h ≤ w

theorem Slow.flip (G : Slow h s M D) : Slow h s (fun m => M (-m)) (fun y => D (-y)) :=
  ⟨fun a b c d => G.late a b c d⟩

/-- The facts on births from the left neighbour. -/
structure Half (L R : ℤ) (h s E : ℝ) (M J : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (A : ℤ → ℝ → ℕ)
    (B C : ℤ → ℝ → Prop) : Prop extends Core L R h s E M J D A B C where
  lip : ∀ {z}, s ≤ z → z ≤ E → M (L-1) z
  load : ∀ {n b z}, L ≤ n → n < R → s < b → b ≤ z → z ≤ E → B n b → (∀ u, b ≤ u → u ≤ z → M n u) → A n z = A (n-1) b+1
  donor : ∀ {n b z}, L ≤ n → n < R → s < b → b ≤ z → z ≤ E → B n b → (∀ u, b ≤ u → u ≤ z → M (n-1) u) →
    A (n-1) z = A (n-1) b
  /-- a donor on the right stands for a while after the birth -/
  firm : ∀ {n b}, L ≤ n → n < R → s < b → b+30*h ≤ E → C n b →
    J (n+1) b ∧ (n+1 < R → ∃ u < b, ∀ z, u ≤ z → z ≤ b+30*h → M (n+1) z)
  /-- a loaded member that loses a child it gave to on its right, and stays open there, is lost -/
  pass : ∀ {n a w z}, L ≤ n → n < R → s < a → B n a → a+3*h ≤ w → w ≤ z → z ≤ E → (∀ u, a ≤ u → u ≤ z → M (n-1) u) →
    (∀ u, a ≤ u → u < w → (L < n → J (n-1) u) ∧ J n u) → (∀ u, a ≤ u → u < w → 0 < A (n-1) u ∧ A (n-1) u < A n u) →
    (∀ u, w ≤ u → u ≤ z → ¬J n u) → z < w+267*h
  /-- and it does not give again -/
  barren : ∀ {n a w b}, L ≤ n → n < R → s < a → B n a → a+3*h ≤ w → w < b → b ≤ E → (∀ u, a ≤ u → u ≤ b → M (n-1) u) →
    (∀ u, a ≤ u → u < w → (L < n → J (n-1) u) ∧ J n u) → (∀ u, a ≤ u → u < w → 0 < A (n-1) u ∧ A (n-1) u < A n u) →
    (∀ u, w ≤ u → u < b → ¬J n u) → ¬B n b

/-- The mirror image. -/
theorem Core.flip (K : Core L R h s E M J D A B C) :
    Core (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)) := by
  constructor
  · intro n t w d
    have := K.band d
    omega
  · exact fun d => K.stay d
  · exact fun a b => K.gone (by omega) (by omega)
  · intro n o z a b c d e f g
    obtain ⟨b,p,q,r,t,u⟩ := K.born (n:=-n) (by omega) (by omega) c d e f g
    exact ⟨b,p,q,r,t,u.symm⟩
  · exact fun n z => K.cap _ z
  · exact fun a b => K.same (by omega) (by omega)
  intro n o t w d a b c e
  refine (K.cause d a b c e).imp_right ?_
  rintro ⟨i,p,q,r,m,l,l',x⟩
  refine ⟨i,p,q,r,m,?_,?_,?_⟩
  · rwa [show 1-n = -n+1 by ring]
  · rwa [show 1-(n+1) = -n by ring]
  rw [show -(n-1) = -n+1 by ring,show -(n+1) = -n-1 by ring]
  exact x.symm

/-- A closed row that loses nothing in the next dwell loses nothing any more. -/
theorem World.sealed (W : World L R h z₀ z₁ M J D Ev) (band : ∀ {n t w}, D n t w → L ≤ n ∧ n < R) {z : ℝ}
    (low : z₀ ≤ z) (shut : ∀ m, L ≤ m → m ≤ R → J m z) (quiet : ∀ y t w, D y t w → z < w → w < z+h → False) :
    ∀ y t w, D y t w → ¬z < w := by
  intro y t w d zw
  let F := Ev.filter fun w => z < w ∧ ∃ y t, D y t w
  obtain ⟨w₁,hw,least⟩ := Finset.exists_min_image F id ⟨w,Finset.mem_filter.mpr ⟨(W.short d).2.2.1,zw,y,t,d⟩⟩
  obtain ⟨-,zw₁,y₁,t₁,d₁⟩ := Finset.mem_filter.mp hw
  obtain ⟨tw,wt,-,-⟩ := W.short d₁
  obtain ⟨Ly,yR⟩ := band d₁
  rcases lt_or_ge t₁ z with early|late
  · exact quiet _ _ _ d₁ zw₁ (by linarith)
  have holds (m) (Lm : L ≤ m) (mR : m ≤ R) : J m t₁ := by
    by_contra no
    obtain ⟨n,t',w',-,-,-,d',a,b⟩ := W.cut Lm mR low late (tw.le.trans (W.stop d₁)) (shut m Lm mR) no
    have := least w' (Finset.mem_filter.mpr ⟨(W.short d').2.2.1,a,n,t',d'⟩)
    simp only [id] at this
    linarith
  exact W.last d₁ ⟨holds _ Ly (by omega),holds _ (by omega) (by omega)⟩

section
variable (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
  (H : Half L R h s E M J D A B C) (low : z₀ ≤ s) (top : E ≤ z₁)
include W G T H low

omit G in
/-- A child of the right neighbour that is tied to the left end closes the hole for good. -/
theorem Half.cross {n : ℤ} {b E' : ℝ} (Ln : L ≤ n) (nR : n < R) (sb : s < b) (bE : b+30*h ≤ E) (c : C n b)
    (new : ∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y) (long : b+h ≤ E')
    (lft : ∀ u, b ≤ u → u < E' → left J L n u) : ∀ y t w, D y t w → ¬b < w := by
  have pos := W.pos
  obtain ⟨tie,peer⟩ := H.firm Ln nR sb bE c
  have rgt : n+1 < R → ∀ z, b ≤ z → z ≤ b+30*h → M (n+1) z ∧ right J R (n+1) z := by
    intro lt z bz zb
    obtain ⟨u,ub,all⟩ := peer lt
    obtain ⟨y,uy,yb,no⟩ := new (max u s) (max_lt ub sb)
    have uy' := (le_max_left u s).trans uy
    refine ⟨all z (by linarith) zb,?_⟩
    rcases T (n:=n+1) (y:=y) (z:=b+30*h) (by omega) lt ((le_max_right u s).trans uy) (by linarith) bE
      (fun v p q => all v (by linarith) q) with g|g
    · exact g z (by linarith) zb
    exact (no (W.ends (g y le_rfl (by linarith) n Ln (by omega))).2).elim
  refine W.sealed H.band (by linarith) (fun m Lm mR => ?_) (fun y t w d bw wb => ?_)
  · rcases lt_trichotomy m (n+1) with lt|rfl|lt
    · exact lft b le_rfl (by linarith) m Lm (by omega)
    · exact tie
    exact (rgt (by omega) b le_rfl (by linarith)).2 m lt mR
  obtain ⟨Ly,yR⟩ := H.band d
  refine (W.short d).2.2.2 ?_
  have here := lft w bw.le (by linarith)
  rcases lt_trichotomy y (n+1) with lt|rfl|lt
  · exact (W.ends (here y Ly (by omega))).2
  · exact (rgt yR w bw.le (by linarith)).1
  exact (W.ends ((rgt (by omega) w bw.le (by linarith)).2 y lt (by omega))).2

/-- The life of a refill lost while tied to the left end: it was born from its left neighbour. -/
theorem Half.life {n : ℤ} {o t w : ℝ} (Ln : L ≤ n) (nR : n < R) (d : D n t w) (so : s ≤ o) (ow : o < w)
    (away : ¬M n o) (lt : left J L n t) (room : w+50*h ≤ E) :
    ∃ b, s < b ∧ b ≤ t ∧ b+254*h ≤ w ∧ B n b ∧ (∀ u, b ≤ u → u < w → M n u) ∧ (∀ u, b ≤ u → u < w → left J L n u) ∧
      ∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y := by
  have pos := W.pos
  obtain ⟨tw,wt,-,dead⟩ := W.short d
  have ot : o < t := by
    by_contra! no
    exact away (H.stay d o no ow)
  obtain ⟨b,ob,bt,run,new,side⟩ := H.born Ln nR so ot.le (by linarith) away (H.stay d t le_rfl tw)
  have sb : s < b := so.trans_lt ob
  have here (u) (bu : b ≤ u) (uw : u < w) : M n u := by
    rcases le_total u t with g|g
    · exact run u bu g
    exact H.stay d u g uw
  have lft (u) (bu : b ≤ u) (uw : u < w) : left J L n u := by
    have up := le_max_left u t
    have up' := le_max_right u t
    have cap : max u t < w := max_lt uw tw
    rcases T (y:=b) (z:=max u t) Ln nR sb.le (bu.trans up) (by linarith)
      (fun v p q => here v p (q.trans_lt cap)) with g|g
    · exact (W.last d ⟨lt n Ln le_rfl,g t bt up' (n+1) (by omega) (by omega)⟩).elim
    exact g u bu up
  have age : b+254*h ≤ w := by
    obtain ⟨y,p,q,no⟩ := new (max o (b-h)) (max_lt ob (by linarith))
    have := G.late (so.trans ((le_max_left _ _).trans p)) (by linarith) d no
    have := (le_max_right o (b-h)).trans p
    linarith
  refine ⟨b,sb,bt,age,side.resolve_right fun c => ?_,here,lft,new⟩
  exact Half.cross W T H low Ln nR sb (by linarith) c new (E':=w) (by linarith) lft _ _ _ d (by linarith)

include top in
/-- When the donor of a lost refill stands for 268 dwells more, the hole closes in that time for good. -/
theorem Half.closes {n : ℤ} {b t w : ℝ} (Ln : L ≤ n) (nR : n < R) (d : D n t w) (sb : s < b) (kid : B n b)
    (age : b+254*h ≤ w)
    (lft : ∀ u, b ≤ u → u < w → left J L n u) (loads : ∀ u, b ≤ u → u < w → 0 < A (n-1) u ∧ A (n-1) u < A n u)
    (room : w+320*h ≤ E) (all : ∀ u, b ≤ u → u ≤ w+268*h → M (n-1) u) :
    ∃ z, w ≤ z ∧ z ≤ w+268*h ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
  have pos := W.pos
  obtain ⟨tw,wt,-,dead⟩ := W.short d
  have links (u) (bu : b ≤ u) (uw : u < w) : (L < n → J (n-1) u) ∧ J n u :=
    ⟨fun lt => lft u bu uw _ (by omega) (by omega),lft u bu uw n Ln le_rfl⟩
  have nT : ¬J n w := fun g => dead (W.ends g).2
  have keepL (u) (bu : b ≤ u) (uw : u ≤ w+268*h) : left J L (n-1) u := by
    rcases Ln.eq_or_lt with rfl|Lp
    · intro m a b; omega
    rcases T (y:=b) (z:=w+268*h) (n:=n-1) (by omega) (by omega) sb.le (by linarith) (by linarith) all with g|g
    · exact (nT (g w (by linarith) (by linarith) n (by omega) nR.le)).elim
    exact g u bu uw
  obtain ⟨z,wz,zw,tie⟩ : ∃ z, w ≤ z ∧ z ≤ w+267*h ∧ J n z := by
    by_contra! none
    have := H.pass (z:=w+267*h) Ln nR sb kid (by linarith) (by linarith) (by linarith)
      (fun u p q => all u p (by linarith)) links loads none
    linarith
  have absent (u) (wu : w ≤ u) (uw : u < w+87*h) : ¬M n u := fun m => by
    have := W.back Ln nR (show z₀ ≤ t by linarith) tw.le wu (by linarith) (H.stay d t le_rfl tw) dead m
    linarith
  have old {t' w' : ℝ} (d' : D n t' w') (a : w+87*h ≤ w') : w+341*h ≤ w' := by
    have := G.late (o:=w+86*h) (by linarith) (by linarith) d' (absent _ (by linarith) (by linarith))
    linarith
  obtain ⟨c,wc,cz,run,new,side⟩ := H.born Ln nR (show s ≤ w by linarith) wz (by linarith) dead (W.ends tie).2
  have wc' : w+87*h ≤ c := by
    by_contra! g
    exact absent c wc.le g (run c le_rfl cz)
  have stand (u) (cu : c ≤ u) (uw : u ≤ w+268*h) : M n u := by
    by_contra no
    obtain ⟨t',w',d',a,b',-⟩ := H.gone Ln nR (show s ≤ c by linarith) cu (by linarith) (run c le_rfl cz) no
    have := old d' (by linarith)
    linarith
  have bare (u) (wu : w ≤ u) (uc : u < c) : ¬J n u := fun g => by
    have m := (W.ends g).2
    have wu' : w+87*h ≤ u := by
      by_contra! g
      exact absent u wu g m
    obtain ⟨y,uy,yc,no⟩ := new u uc
    obtain ⟨t',w',d',a,b',-⟩ := H.gone Ln nR (show s ≤ u by linarith) uy (by linarith) m no
    have := old d' (by linarith)
    linarith
  have side := side.resolve_left (H.barren Ln nR sb kid (by linarith) wc (by linarith)
    (fun u p q => all u p (by linarith)) links loads bare)
  rcases T (y:=c) (z:=w+268*h) Ln nR (by linarith) (by linarith) (by linarith) stand with g|g
  swap
  · exact ⟨c,wc.le,by linarith,Half.cross W T H low Ln nR (by linarith) (by linarith) side new
      (E':=w+268*h) (by linarith) (fun u p q => g u p q.le)⟩
  refine ⟨z,wz,by linarith,W.sealed H.band (by linarith) (fun m Lm mR => ?_) (fun y t' w' d' a b' => ?_)⟩
  · rcases lt_trichotomy m n with lt|rfl|lt
    · exact keepL z (by linarith) (by linarith) m Lm (by omega)
    · exact tie
    exact g z cz (by linarith) m lt mR
  obtain ⟨Ly,yR⟩ := H.band d'
  refine (W.short d').2.2.2 ?_
  rcases lt_trichotomy y n with lt|rfl|lt
  · exact (W.ends (keepL w' (by linarith) (by linarith) y Ly (by omega))).2
  · exact stand w' (by linarith) (by linarith)
  exact (W.ends (g w' (by linarith) (by linarith) y lt (by omega))).2

include top in
/-- A refill tied to the left end that is lost with more load than pitches behind it takes an old member with it,
or the hole closes for good. -/
theorem Half.descend (i : ℕ) : ∀ {n : ℤ} {o t w : ℝ}, n = L+i → n < R → D n t w → s ≤ o → o < w → ¬M n o →
    left J L n t → i+2 ≤ A n t → w+(i+1)*(268*h)+60*h ≤ E →
    (∃ m t' w', D m t' w' ∧ w ≤ w' ∧ w' ≤ w+(i+1)*(268*h) ∧ ∀ u, s ≤ u → u < w' → M m u) ∨
      ∃ z, w ≤ z ∧ z ≤ w+(i+1)*(268*h) ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
  have pos := W.pos
  induction i with
  | zero =>
    intro n o t w hn nR d so ow away lt full room
    obtain rfl : n = L := by simpa using hn
    push_cast at room ⊢
    obtain ⟨tw,wt,-,-⟩ := W.short d
    obtain ⟨b,sb,bt,age,side,here,lft,-⟩ := Half.life W G T H low le_rfl nR d so ow away lt (by linarith)
    have base := H.load le_rfl nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
    have loads (u) (bu : b ≤ u) (uw : u < w) : 0 < A (n-1) u ∧ A (n-1) u < A n u := by
      rw [H.donor le_rfl nR sb bu (by linarith) side (fun v p q => H.lip (by linarith) (by linarith)),
        H.load le_rfl nR sb bu (by linarith) side (fun v p q => here v p (q.trans_lt uw))]
      omega
    obtain ⟨z,p,q,rest⟩ := Half.closes W G T H low top le_rfl nR d sb side age lft loads (by linarith)
      (fun u p q => H.lip (by linarith) (by linarith))
    exact .inr ⟨z,p,by linarith,rest⟩
  | succ i ih =>
    intro n o t w hn nR d so ow away lt full room
    have grow : (0:ℝ) ≤ (i+1)*(268*h) := by positivity
    have step : ((i+1:ℕ)+1:ℝ)*(268*h) = (i+1)*(268*h)+268*h := by push_cast; ring
    rw [step] at room ⊢
    have Lp : L < n := by push_cast at hn; omega
    have Ln := Lp.le
    have pR : n-1 < R := by omega
    obtain ⟨tw,wt,-,dead⟩ := W.short d
    obtain ⟨b,sb,bt,age,side,here,lft,-⟩ := Half.life W G T H low Ln nR d so ow away lt (by linarith)
    have base := H.load Ln nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
    have stands (u) (bu : b ≤ u) (uw : u < w) : M (n-1) u := (W.ends (lft u bu uw n Ln le_rfl)).1
    have loads (u) (bu : b ≤ u) (uw : u < w) : 0 < A (n-1) u ∧ A (n-1) u < A n u := by
      rw [H.donor Ln nR sb bu (by linarith) side (fun v p q => stands v p (q.trans_lt uw)),
        H.load Ln nR sb bu (by linarith) side (fun v p q => here v p (q.trans_lt uw))]
      omega
    by_cases all : ∀ u, b ≤ u → u ≤ w+268*h → M (n-1) u
    · by_cases big : w+320*h ≤ E
      · obtain ⟨z,p,q,rest⟩ := Half.closes W G T H low top Ln nR d sb side age lft loads big all
        exact .inr ⟨z,p,by linarith,rest⟩
      have : (268*h:ℝ) ≤ (i+1)*(268*h) := by
        have : (0:ℝ) ≤ i*(268*h) := by positivity
        linarith
      linarith
    have nT : ¬J n w := fun g => dead (W.ends g).2
    push Not at all
    obtain ⟨u,bu,uw,no⟩ := all
    obtain ⟨t',w',d',bw',wu,keep⟩ := H.gone (by omega) pR sb.le bu (by linarith) (stands b le_rfl (by linarith)) no
    obtain ⟨tw',wt',-,dead'⟩ := W.short d'
    have ww : w ≤ w' := by
      by_contra! g
      exact dead' (stands w' bw'.le g)
    have tb : b ≤ t' := by linarith
    have wt₁ : w ≤ t' := by
      by_contra! g
      refine W.last d' ⟨lft t' tb g _ (by omega) (by omega),?_⟩
      rw [show n-1+1 = n by ring]
      exact lft t' tb g n Ln le_rfl
    by_cases old : ∀ v, s ≤ v → v < w' → M (n-1) v
    · exact .inl ⟨n-1,t',w',d',ww,by linarith,old⟩
    push Not at old
    obtain ⟨o',so',ow',away'⟩ := old
    have lft' : left J L (n-1) t' := by
      rcases T (y:=b) (z:=t') (n:=n-1) (by omega) pR sb.le tb (by linarith)
        (fun v p q => keep v p (q.trans_lt tw')) with g|g
      · exact (nT (g w (by linarith) wt₁ n (by omega) nR.le)).elim
      exact g t' tb le_rfl
    have load' := H.donor Ln nR sb tb (by linarith) side (fun v p q => keep v p (q.trans_lt tw'))
    rcases ih (n:=n-1) (by push_cast at hn; omega) pR d' so' ow' away' lft' (by omega) (by linarith) with
      ⟨m,t₂,w₂,d₂,p,q,old⟩|⟨z,p,q,rest⟩
    · exact .inl ⟨m,t₂,w₂,d₂,ww.trans p,by linarith,old⟩
    exact .inr ⟨z,ww.trans p,by linarith,rest⟩
end

/-- Every stay from 25200 dwells on is tied through to one end. -/
theorem Settled.ties {s₁ : ℝ} (W : World L R h z₀ z₁ M J D Ev) (G : Settled L R h s₁ E M J D) (thin : R ≤ L+21)
    (low : z₀ ≤ s₁) (top : E ≤ z₁) : Ties L R (s₁+25200*h) E M J := by
  have pos := W.pos
  intro n y z Ln nR sy yz zE stay
  by_cases away : ∃ o, s₁ ≤ o ∧ o ≤ y ∧ ¬M n o
  · obtain ⟨o,so,oy,no⟩ := away
    exact G.born Ln nR so oy yz zE no stay
  push Not at away
  have whole (u) (su : s₁ ≤ u) (uz : u ≤ z) : M n u := by
    rcases le_total u y with g|g
    · exact away u su g
    exact stay u g uz
  obtain ⟨g,sg,gE,tied⟩ := W.orphan (s:=s₁) (E:=s₁+25200*h) (k:=n)
    ⟨fun a b c d e f => G.born a b c d e (by linarith),G.late,fun a b c d => G.bare a b c (by linarith)⟩
    thin Ln nR low (by linarith) le_rfl (fun u p q => whole u p (by linarith))
  rcases tied with t|t
  · exact .inl fun u p q => W.firm_right Ln (by linarith) (by linarith) (fun v a b => whole v (by linarith) b)
      (fun v a b => t v a (by linarith)) u (by linarith) q
  exact .inr fun u p q => W.firm_left nR (by linarith) (by linarith) (fun v a b => whole v (by linarith) b)
      (fun v a b => t v a (by linarith)) u (by linarith) q

/-- What a mark says: a refill lost with less than the full load F lost a neighbour of higher load shortly before,
or an old member. -/
def Blamed (h s E : ℝ) (F : ℕ) (M : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (A : ℤ → ℝ → ℕ) : Prop :=
  ∀ {n o t w}, s ≤ o → o < w → w+50*h ≤ E → D n t w → ¬M n o → A n t = F ∨
    ∃ m t' w', D m t' w' ∧ w' ≤ w ∧ w ≤ w'+532*h ∧ ((∀ u, s ≤ u → u < w' → M m u) ∨ (A n t < A m t' ∧ A m t' ≤ F))

/-- The blame for a refill tied to the left end. -/
theorem Half.blame (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (H : Half L R h s E M J D A B C) (low : z₀ ≤ s) (top : E ≤ z₁)
    {n : ℤ} {o t w : ℝ} (so : s ≤ o) (ow : o < w) (room : w+50*h ≤ E) (d : D n t w) (away : ¬M n o)
    (lt : left J L n t) : A n t = 43 ∨ ∃ m t' w', D m t' w' ∧ w' ≤ w ∧ w ≤ w'+532*h ∧
      ((∀ u, s ≤ u → u < w' → M m u) ∨ (A n t < A m t' ∧ A m t' ≤ 43)) := by
  have pos := W.pos
  obtain ⟨Ln,nR⟩ := H.band d
  obtain ⟨tw,wt,-,-⟩ := W.short d
  refine (H.cause d so ow (by linarith) away).imp_right ?_
  rintro ⟨i,oi,it,ti,mid,-,link,more⟩
  obtain ⟨b,sb,bt,-,side,here,lft,new⟩ := Half.life W G T H low Ln nR d so ow away lt room
  have bi : b ≤ i := by
    by_contra! g
    obtain ⟨y,p,q,no⟩ := new i g
    exact no (mid y p (q.le.trans bt))
  have iw : i < w := it.trans_lt tw
  have base := H.load Ln nR sb bt (by linarith) side (fun u p q => here u p (q.trans_lt tw))
  have mate := H.donor Ln nR sb bi (by linarith) side
    (fun u p q => (W.ends (lft u p (q.trans_lt iw) n Ln le_rfl)).1)
  have more : A n t < A (n+1) i := more.resolve_left (by omega)
  obtain ⟨n',t',w',hn,-,-,d',a,c⟩ := W.cut (m:=n+1) (by omega) (by omega) (show z₀ ≤ i by linarith) it (by linarith) link
    (fun g => W.last d ⟨lt n Ln le_rfl,g⟩)
  have lost : ¬M (n+1) w' := by
    rcases hn with rfl|rfl
    · exact (W.short d').2.2.2
    simp only [add_sub_cancel_right] at d'
    exact ((W.short d').2.2.2 (mid w' a.le c)).elim
  have peer := (W.ends link).2
  have mR : n+1 < R := by
    rcases hn with rfl|rfl
    · exact (H.band d').2
    simp only [add_sub_cancel_right] at d'
    exact ((W.short d').2.2.2 (mid w' a.le c)).elim
  obtain ⟨t₁,w₁,d₁,p,q,keep⟩ := H.gone (by omega) mR (show s ≤ i by linarith) a.le (by linarith) peer lost
  obtain ⟨tw₁,-,-,-⟩ := W.short d₁
  refine ⟨n+1,t₁,w₁,d₁,by linarith,by linarith,?_⟩
  by_cases old : ∀ u, s ≤ u → u < w₁ → M (n+1) u
  · exact .inl old
  push Not at old
  obtain ⟨o₁,so₁,ow₁,no⟩ := old
  have o₁i : o₁ < i := by
    by_contra! g
    exact no (keep o₁ g ow₁)
  have o₁t : o₁ < t₁ := by
    by_contra! g
    exact no (H.stay d₁ o₁ g ow₁)
  have eq : A (n+1) t₁ = A (n+1) i := by
    rcases le_total t₁ i with g|g
    · exact H.same (by omega) mR so₁ o₁t g (by linarith) no (fun u x y => H.stay d₁ u x (y.trans_lt p))
    exact (H.same (by omega) mR so₁ o₁i g (by linarith) no (fun u x y => keep u x (y.trans_lt tw₁))).symm
  exact .inr ⟨by omega,H.cap _ _⟩

/-- Behind every loss there is, a while before, the loss of an old member or of a full refill. -/
theorem Blamed.source {F : ℕ} (pos : 0 < h) (X : Blamed h s E F M D A) (i : ℕ) : ∀ {n t w}, D n t w → F ≤ A n t+i →
    s+(i+1)*(532*h) ≤ w → w+50*h ≤ E → ∃ m t' w', D m t' w' ∧ w' ≤ w ∧ w ≤ w'+i*(532*h) ∧
      ((∀ u, s ≤ u → u < w' → M m u) ∨ (F ≤ A m t' ∧ ∃ o, s ≤ o ∧ o < w' ∧ ¬M m o)) := by
  induction i with
  | zero =>
    intro n t w d full late room
    refine ⟨n,t,w,d,le_rfl,by simp,?_⟩
    by_cases old : ∀ u, s ≤ u → u < w → M n u
    · exact .inl old
    push Not at old
    exact .inr ⟨full,old⟩
  | succ i ih =>
    intro n t w d full late room
    have grow : (0:ℝ) ≤ (i+1)*(532*h) := by positivity
    have step : ((i+1:ℕ):ℝ)*(532*h) = i*(532*h)+532*h := by push_cast; ring
    have step' : ((i+1:ℕ)+1:ℝ)*(532*h) = (i+1)*(532*h)+532*h := by push_cast; ring
    rw [step'] at late
    rw [step]
    have g₀ : (0:ℝ) ≤ i*(532*h) := by positivity
    by_cases old : ∀ u, s ≤ u → u < w → M n u
    · exact ⟨n,t,w,d,le_rfl,by linarith,.inl old⟩
    push Not at old
    obtain ⟨o,so,ow,no⟩ := old
    rcases X so ow room d no with eq|⟨m,t',w',d',a,b,old|⟨more,-⟩⟩
    · exact ⟨n,t,w,d,le_rfl,by linarith,.inr ⟨eq.ge,o,so,ow,no⟩⟩
    · exact ⟨m,t',w',d',a,by linarith,.inl old⟩
    obtain ⟨m₂,t₂,w₂,d₂,p,q,why⟩ := ih d' (by omega) (by linarith) (by linarith)
    exact ⟨m₂,t₂,w₂,d₂,p.trans a,by linarith,why⟩

/-- Mirror images of the ties. -/
theorem Ties.flip (T : Ties L R s E M J) : Ties (1-R) (1-L) s E (fun m => M (-m)) (fun m => J (1-m)) := by
  intro n y z a b c d e f
  rcases T (n:=-n) (by omega) (by omega) c d e f with g|g
  · exact .inr fun u p q => by simpa using flip_left.mpr (g u p q)
  exact .inl fun u p q => by simpa using flip_right.mpr (g u p q)

/-- A member lost at t was tied through to one end then. -/
theorem Ties.at (T : Ties L R s E M J) (K : Core L R h s E M J D A B C) (W : World L R h z₀ z₁ M J D Ev)
    {n : ℤ} {t w : ℝ} (d : D n t w) (st : s ≤ t) (wE : w ≤ E) : left J L n t ∨ right J R n t := by
  obtain ⟨Ln,nR⟩ := K.band d
  have tw := (W.short d).1
  rcases T (y:=t) (z:=t) Ln nR st le_rfl (by linarith)
    (fun u p q => by rw [le_antisymm q p]; exact K.stay d t le_rfl tw) with g|g
  · exact .inr (g t le_rfl le_rfl)
  exact .inl (g t le_rfl le_rfl)

/-- Every loss lies shortly before or after the loss of an old member, or shortly before the date from which on
nothing is lost, or near the end of the window. -/
theorem toll (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (H : Half L R h s E M J D A B C)
    (H' : Half (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
    (thin : R ≤ L+21) (low : z₀ ≤ s) (top : E ≤ z₁) {n : ℤ} {t w : ℝ}
    (d : D n t w) (late : s+23500*h ≤ w) (room : w+5800*h ≤ E) :
    (∃ m t' w', D m t' w' ∧ (∀ u, s ≤ u → u < w' → M m u) ∧ w' ≤ w+5700*h ∧ w ≤ w'+22900*h) ∨
      ∃ z, w ≤ z+22900*h ∧ z ≤ w+5700*h ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
  have pos := W.pos
  have X : Blamed h s E 43 M D A := by
    intro n o t w so ow room d away
    have ot : o < t := by
      by_contra! g
      exact away (H.stay d o g ow)
    rcases T.at H.toCore W d (by linarith) (by linarith) with g|g
    · exact Half.blame W G T H low top so ow room d away g
    obtain eq|⟨m,t',w',d',x⟩ := Half.blame W.flip G.flip T.flip H' low top (n:=-n) (o:=o) (t:=t) (w:=w)
      so ow room (by simpa using d) (by simpa using away)
      (flip_left.mpr (by simpa using g))
    · exact .inl (by simpa using eq)
    refine .inr ⟨-m,t',w',d',?_⟩
    simpa using x
  obtain ⟨m,t',w',d',a,b,old|⟨full,o,so,ow,no⟩⟩ := X.source pos 43 d (by omega) (by push_cast; linarith) (by linarith)
  · exact .inl ⟨m,t',w',d',old,by linarith,by push_cast at b; linarith⟩
  push_cast at b
  obtain ⟨Lm,mR⟩ := H.band d'
  obtain ⟨tw,wt,-,-⟩ := W.short d'
  have size (i : ℕ) (hi : i ≤ 20) : (i+1:ℝ)*(268*h) ≤ 21*(268*h) := by
    have : (i:ℝ) ≤ 20 := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have ot : o < t' := by
    by_contra! g
    exact no (H.stay d' o g ow)
  rcases T.at H.toCore W d' (by linarith) (by linarith) with g|g
  · have hi : (m-L).toNat ≤ 20 := by omega
    have := size _ hi
    rcases Half.descend W G T H low top (m-L).toNat (by omega) mR d' so ow no g (by omega) (by linarith) with
      ⟨m₂,t₂,w₂,d₂,p,q,old⟩|⟨z,p,q,rest⟩
    · exact .inl ⟨m₂,t₂,w₂,d₂,old,by linarith,by linarith⟩
    exact .inr ⟨z,by linarith,by linarith,rest⟩
  have hi : (-m-(1-R)).toNat ≤ 20 := by omega
  have := size _ hi
  rcases Half.descend W.flip G.flip T.flip H' low top (-m-(1-R)).toNat (n:=-m) (by omega) (by omega)
      (by simpa using d') so ow (by simpa using no) (flip_left.mpr (by simpa using g)) (by simp only [neg_neg]; omega)
      (by linarith) with
    ⟨m₂,t₂,w₂,d₂,p,q,old⟩|⟨z,p,q,rest⟩
  · exact .inl ⟨-m₂,t₂,w₂,d₂,old,by linarith,by linarith⟩
  exact .inr ⟨z,by linarith,by linarith,fun y t' w' d => rest (-y) t' w' (by simpa using d)⟩
end
end Gacs.Paper.Frontier.Front
#print axioms Gacs.Paper.Frontier.Front.toll
