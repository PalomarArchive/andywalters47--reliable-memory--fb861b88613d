module

public import Short22.WallFront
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

/-! Every late loss of a band at an end is the loss of an old member, or lies shortly before or after the loss of a loaded
old member, or near one date Z. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s s₁ E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

/-- What is special at the wall on the right. The link R says that the last pitch is there. A row of at most 22 pitches
at the wall gives no births to its left, and its first member does not stay open on the left for 267 dwells. -/
structure AtWall (L R : ℤ) (h s E : ℝ) (M J : ℤ → ℝ → Prop) (C : ℤ → ℝ → Prop) : Prop where
  tip : ∀ z, J R z ↔ M (R-1) z
  shallow : ∀ {n b}, R ≤ n+23 → ¬C n b
  purge : ∀ {n c}, L ≤ n → n < R → R ≤ n+22 → s ≤ c → c+271*h ≤ E → (∀ u, c ≤ u → u ≤ c+271*h → M n u) →
    ∃ u, c ≤ u ∧ u ≤ c+267*h ∧ J n u

section
variable (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
  (F : Frame L R h s E M J D A B C)
  (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
  (K : AtWall L R h s E M J C) (low : z₀ ≤ s) (top : E ≤ z₁)
include W T

include F' in
/-- A birth from the left: the donor is tied through to the lip. -/
theorem kid_left {n : ℤ} {b l : ℝ} (Ln : L ≤ n) (nR : n < R) (sb : s < b) (bE : b+30*h ≤ E) (kid : B n b)
    (new : ∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y) (sl : s ≤ l) (lb : l < b) :
    J n b ∧ (∃ y, l ≤ y ∧ y < b ∧ ¬M n y ∧ ∀ u, y ≤ u → u ≤ b+30*h → left J L (n-1) u) := by
  have pos := W.pos
  obtain ⟨tie,peer⟩ := F'.firm (n:=-n) (b:=b) (by omega) (by omega) sb bE (by simpa using kid)
  have tie : J n b := by
    have := tie
    rwa [show 1-(-n+1) = n by ring] at this
  refine ⟨tie,?_⟩
  rcases Ln.eq_or_lt with rfl|lt
  · obtain ⟨y,p,q,no⟩ := new l lb
    exact ⟨y,p,q,no,fun u _ _ m a c => by omega⟩
  obtain ⟨u,ub,all⟩ := peer (by omega)
  obtain ⟨y,p,q,no⟩ := new (max u l) (max_lt ub lb)
  refine ⟨y,(le_max_right u l).trans p,q,no,?_⟩
  have up := (le_max_left u l).trans p
  rcases T (n:=n-1) (y:=y) (z:=b+30*h) (by omega) (by omega) (sl.trans ((le_max_right u l).trans p)) (by linarith) bE
    (fun v a c => by have := all v (up.trans a) c; rwa [show -(-n+1) = n-1 by ring] at this) with g|g
  · exact (no (W.ends (g y le_rfl (by linarith) n (by omega) nR.le)).2).elim
  exact g

include F in
/-- A birth from the right: the donor is tied through to the wall. -/
theorem kid_right {n : ℤ} {b l : ℝ} (Ln : L ≤ n) (nR : n+1 < R) (sb : s < b) (bE : b+30*h ≤ E) (kid : C n b)
    (new : ∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y) (sl : s ≤ l) (lb : l < b) :
    J (n+1) b ∧ (∃ y, l ≤ y ∧ y < b ∧ ¬M n y ∧ ∀ u, y ≤ u → u ≤ b+30*h → right J R (n+1) u) := by
  have pos := W.pos
  obtain ⟨tie,peer⟩ := F.firm Ln (by omega) sb bE kid
  refine ⟨tie,?_⟩
  obtain ⟨u,ub,all⟩ := peer nR
  obtain ⟨y,p,q,no⟩ := new (max u l) (max_lt ub lb)
  refine ⟨y,(le_max_right u l).trans p,q,no,?_⟩
  have up := (le_max_left u l).trans p
  rcases T (n:=n+1) (y:=y) (z:=b+30*h) (by omega) nR (sl.trans ((le_max_right u l).trans p)) (by linarith) bE
    (fun v a c => all v (up.trans a) c) with g|g
  · exact g
  have := (W.ends (g y le_rfl (by linarith) (n+1) (by omega) le_rfl)).1
  rw [add_sub_cancel_right] at this
  exact (no this).elim

include G F F' K low top

omit top in
/-- When the last pitch comes back, the row is closed for good. -/
theorem reseal (LR : L < R) (dead : ¬M (R-1) s₁) (ss : s ≤ s₁) {y : ℝ} (sy : s₁ ≤ y) (yE : y+30*h ≤ E)
    (m : M (R-1) y) : ∃ b, s₁ < b ∧ b ≤ y ∧ (∀ m, L ≤ m → m ≤ R → J m b) ∧ ∀ n t w, D n t w → ¬b < w := by
  have pos := W.pos
  obtain ⟨b,sb,by',run,new,side⟩ := F.born (n:=R-1) (by omega) (by omega) ss sy (by linarith) dead m
  have kid := side.resolve_right (K.shallow (by omega))
  obtain ⟨tie,y₀,p,q,no,lft⟩ := kid_left W T F' (l:=max s₁ (b-h)) (by omega) (by omega) (ss.trans_lt sb) (by linarith)
    kid new (ss.trans (le_max_left _ _)) (max_lt sb (by linarith))
  have p₁ := (le_max_left s₁ (b-h)).trans p
  have p₂ := (le_max_right s₁ (b-h)).trans p
  have all (m : ℤ) (Lm : L ≤ m) (mR : m ≤ R) : J m b := by
    rcases (show m ≤ R-1-1 ∨ m = R-1 ∨ m = R by omega) with a|rfl|rfl
    · exact lft b q.le (by linarith) m Lm a
    · exact tie
    exact (K.tip b).mpr (run b le_rfl by')
  refine ⟨b,sb,by',all,W.shut F.band (by linarith) all fun x Lx xR u bu ub => ?_⟩
  rcases (show x ≤ R-1-1 ∨ x = R-1 by omega) with a|rfl
  · exact (W.ends (lft u (by linarith) (by linarith) x Lx a)).2
  by_contra gone
  obtain ⟨t,w,d,bw,wu,-⟩ := F.gone (by omega) (by omega) (ss.trans sb.le) bu.le (by linarith) (run b le_rfl by') gone
  have := G.late (o:=y₀) (ss.trans p₁) (by linarith) d no
  linarith

/-- Once the last pitch is gone, `Wall` holds. -/
theorem wall_of_gone (LR : L < R) (dead : ¬M (R-1) s₁) (ss : s ≤ s₁) {t₁ : ℝ} {y₁ : ℤ} (d₁ : D y₁ t₁ s₁) :
    Wall L R s s₁ (E-31*h) M J C := by
  have pos := W.pos
  have closed {y : ℝ} (sy : s₁ ≤ y) (yE : y+30*h ≤ E) (m : M (R-1) y) :
      ∀ u, y ≤ u → u ≤ E → ∀ m, L ≤ m → m ≤ R → J m u := by
    obtain ⟨b,sb,by',all,none⟩ := reseal W G T F F' K low LR dead ss sy yE m
    exact fun u yu uE => W.shut_ties (by linarith) (by linarith) (by linarith) all none
  constructor
  · intro n o y z Ln nR so oy yz sz zE away stay u yu uz
    rcases T Ln nR (so.trans oy) yz (by linarith) stay with g|g
    swap
    · exact g u yu uz
    rcases le_total y s₁ with ys|sy
    · exact (dead ((K.tip _).mp (g s₁ ys sz R nR le_rfl))).elim
    have := closed sy (by linarith) ((K.tip _).mp (g y le_rfl yz R nR le_rfl)) u yu (by linarith)
    exact fun m a c => this m a (by omega)
  intro n b z Ln nR sb bz sz zE stay new kid
  have nR' : n+1 < R := by
    by_contra! no
    exact K.shallow (n:=n) (b:=b) (by omega) kid
  rcases lt_or_ge s₁ b with later|early
  · obtain ⟨-,y,p,q,no,rgt⟩ := kid_right W T F (l:=s₁) Ln nR' sb (by linarith) kid new ss later
    have := closed p (by linarith) ((K.tip _).mp (rgt y le_rfl (by linarith) R nR' le_rfl)) y le_rfl (by linarith) n Ln nR.le
    exact no (W.ends this).2
  obtain ⟨tie,y,p,q,no,rgt⟩ := kid_right W T F (l:=s) Ln nR' sb (by linarith) kid new le_rfl sb
  by_cases near₀ : s₁ ≤ b+30*h
  · exact dead ((K.tip _).mp (rgt s₁ (by linarith) near₀ R nR' le_rfl))
  push Not at near₀
  rcases T Ln nR sb.le bz (by linarith) stay with g|g
  · exact dead ((K.tip _).mp (g s₁ early sz R nR le_rfl))
  refine W.shut (z:=b) F.band (by linarith) (fun m Lm mR => ?_) (fun x Lx xR u bu ub => ?_) _ _ _ d₁ (by linarith)
  · rcases (show m ≤ n ∨ m = n+1 ∨ n+1 < m by omega) with a|rfl|a
    · exact g b le_rfl bz m Lm a
    · exact tie
    exact rgt b q.le (by linarith) m a mR
  rcases (show x ≤ n ∨ x = n+1 ∨ n+1 < x by omega) with a|rfl|a
  · exact (W.ends (g u bu.le (by linarith) x Lx a)).2
  · have := (W.ends (rgt u (by linarith) (by linarith) (n+1+1) (by omega) (by omega))).1
    rwa [add_sub_cancel_right] at this
  exact (W.ends (rgt u (by linarith) (by linarith) x a xR.le)).2

/-- A short row at the wall that opens on its left is gone soon, or the hole closes for good. -/
theorem crumble (i : ℕ) : ∀ {n : ℤ} {t w : ℝ}, n = R-1-i → L ≤ n → R ≤ n+22 → D n t w → s+46*h ≤ t → ¬J n t →
    w+i*(272*h)+40*h ≤ E →
    (∃ t₁ s₁, D (R-1) t₁ s₁ ∧ w ≤ s₁ ∧ s₁ ≤ w+i*(272*h)) ∨
      ∃ z, w ≤ z ∧ z ≤ w+i*(272*h) ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
  have pos := W.pos
  induction i with
  | zero =>
    intro n t w hn Ln _ d _ _ _
    obtain rfl : n = R-1 := by simpa using hn
    exact .inl ⟨t,w,d,le_rfl,by simp⟩
  | succ i ih =>
    intro n t w hn Ln short d late bare room
    have grow : (0:ℝ) ≤ i*(272*h) := by positivity
    have step : ((i+1:ℕ):ℝ)*(272*h) = i*(272*h)+272*h := by push_cast; ring
    rw [step] at room ⊢
    push_cast at hn
    have nR : n+1 < R := by omega
    obtain ⟨tw,wt,-,dead⟩ := W.short d
    have rgt : ∀ u, t-46*h ≤ u → u ≤ t → right J R n u :=
      (T Ln (by omega) (by linarith) (by linarith) (by linarith) (W.held d)).resolve_right
        (fun g => bare (g t (by linarith) le_rfl n Ln le_rfl))
    have after {t' w' : ℝ} (d' : D (n+1) t' w') (tw' : t < w') : t+7*h < t' := by
      by_contra! g
      have := (W.short d').2.1
      exact W.not_right (y₁:=n) (y₂:=n+1) (t₁:=t) (by omega) nR d' (by linarith) g
        (fun z p q => rgt z (by linarith) q)
    have peer : M (n+1) t := (W.ends (rgt t (by linarith) le_rfl (n+1) (by omega) (by omega))).2
    have stands (u) (tu : t ≤ u) (uw : u ≤ w) : M (n+1) u := by
      by_contra no
      obtain ⟨t',w',d',p,q,-⟩ := F.gone (by omega) nR (by linarith) tu (by linarith) peer no
      have := after d' p
      have := (W.short d').1
      linarith
    have cut : ¬J (n+1) w := fun g => dead (by have := (W.ends g).1; rwa [add_sub_cancel_right] at this)
    by_cases all : ∀ u, w ≤ u → u ≤ w+271*h → M (n+1) u
    swap
    · push Not at all
      obtain ⟨u,wu,uw,no⟩ := all
      obtain ⟨t',w',d',p,q,keep⟩ := F.gone (by omega) nR (by linarith) wu (by linarith) (stands w tw.le le_rfl) no
      have tt := after d' (tw.trans p)
      obtain ⟨tw',wt',-,-⟩ := W.short d'
      have right' := (T (n:=n+1) (y:=t) (z:=t') (by omega) nR (by linarith) (by linarith) (by linarith) (fun v a c => by
        rcases le_total v w with g|g
        · exact stands v a g
        exact keep v g (c.trans_lt tw'))).resolve_right (fun g => cut (g w tw.le (by linarith) (n+1) (by omega) le_rfl))
      have bare' : ¬J (n+1) t' := fun g => W.last d' ⟨g,right' t' (by linarith) le_rfl (n+1+1) (by omega) (by omega)⟩
      rcases ih (n:=n+1) (by omega) (by omega) (by omega) d' (by linarith) bare' (by linarith) with
        ⟨t₁,s₁,d₁,a,c⟩|⟨z,a,c,rest⟩
      · exact .inl ⟨t₁,s₁,d₁,by linarith,by linarith⟩
      exact .inr ⟨z,by linarith,by linarith,rest⟩
    right
    obtain ⟨u,wu,uw,link⟩ := K.purge (n:=n+1) (by omega) nR (by omega) (by linarith) (by linarith) all
    have rgt' := (T (n:=n+1) (y:=w) (z:=w+271*h) (by omega) nR (by linarith) (by linarith) (by linarith) all).resolve_right
      (fun g => cut (g w le_rfl (by linarith) (n+1) (by omega) le_rfl))
    have here : M n u := by have := (W.ends link).1; rwa [add_sub_cancel_right] at this
    obtain ⟨b,wb,bu,run,new,side⟩ := F.born Ln (by omega) (show s ≤ w by linarith) wu (by linarith) dead here
    have kid := side.resolve_right (K.shallow (by omega))
    obtain ⟨tie,y₀,p,q,no,lft⟩ := kid_left W T F' (l:=max w (b-h)) Ln (by omega) (by linarith) (by linarith)
      kid new ((show s ≤ w by linarith).trans (le_max_left _ _)) (max_lt wb (by linarith))
    have p₁ := (le_max_left w (b-h)).trans p
    have p₂ := (le_max_right w (b-h)).trans p
    have wait : w+87*h ≤ b := by
      have := W.back Ln (by omega) (show z₀ ≤ t by linarith) tw.le wb.le (by linarith) (F.stay d t le_rfl tw) dead
        (run b le_rfl bu)
      linarith
    have stay (v) (bv : b ≤ v) (vu : v ≤ u+4*h) : M n v := by
      by_contra gone
      obtain ⟨t',w',d',a,c,-⟩ := F.gone Ln (by omega) (by linarith) bv (by linarith) (run b le_rfl bu) gone
      have := G.late (o:=y₀) (by linarith) (by linarith) d' no
      linarith
    have beyond (x : ℤ) (nx : n < x) (xR : x < R) (v) (wv : w ≤ v) (vu : v ≤ u+4*h) : M x v := by
      rcases (show x = n+1 ∨ n+1 < x by omega) with rfl|a
      · exact all v wv (by linarith)
      exact (W.ends (rgt' v wv (by linarith) x a xR.le)).2
    rcases T (n:=n) (y:=b) (z:=u+4*h) Ln (by omega) (by linarith) (by linarith) (by linarith) stay with g|g
    · refine ⟨b,wb.le,by linarith,W.shut F.band (by linarith) (fun m Lm mR => ?_) (fun x Lx xR v bv vb => ?_)⟩
      · rcases (show m ≤ n-1 ∨ m = n ∨ n < m by omega) with a|rfl|a
        · exact lft b q.le (by linarith) m Lm a
        · exact tie
        exact g b le_rfl (by linarith) m a mR
      rcases (show x ≤ n-1 ∨ x = n ∨ n < x by omega) with a|rfl|a
      · exact (W.ends (lft v (by linarith) (by linarith) x Lx a)).2
      · exact stay v bv.le (by linarith)
      exact beyond x a xR v (by linarith) (by linarith)
    refine ⟨u,wu,by linarith,W.shut F.band (by linarith) (fun m Lm mR => ?_) (fun x Lx xR v uv vu => ?_)⟩
    · rcases (show m ≤ n ∨ m = n+1 ∨ n+1 < m by omega) with a|rfl|a
      · exact g u bu (by linarith) m Lm a
      · exact link
      exact rgt' u wu (by linarith) m a mR
    rcases (show x ≤ n ∨ n < x by omega) with a|a
    · exact (W.ends (g v (by linarith) (by linarith) x Lx a)).2
    exact beyond x a xR v (by linarith) (by linarith)
end

/-- The charge for the losses of a band at an end. -/
theorem end_toll (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (F : Frame L R h s E M J D A B C)
    (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
    (X : EndCauses R h s E M J D A) (K : AtWall L R h s E M J C) (LR : L < R) (size : R ≤ L+42)
    (low : z₀ ≤ s) (top : E ≤ z₁) : ∃ Z : ℝ, ∀ {n t w}, D n t w → w+18000*h ≤ E →
      (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h) := by
  have pos := W.pos
  let Bad (w : ℝ) : Prop := ∃ n t, D n t w ∧ ¬J n t ∧ R ≤ n+22 ∧ s+46*h ≤ t ∧ w+5900*h ≤ E
  -- before the first short row at the wall opens, the band is like a middle band
  have quiet {E' : ℝ} (EE : E' ≤ E) (none : ∀ w ≤ E', w+5900*h ≤ E → ¬Bad w) (room : E'+5900*h ≤ E) {n : ℤ} {t w : ℝ}
      (d : D n t w) (far : w+11400*h ≤ E') : (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      ∃ z, w ≤ z+22900*h ∧ z ≤ w+11300*h ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
    by_cases old : ∀ u, s ≤ u → u < w → M n u
    · exact .inl old
    push Not at old
    obtain ⟨o,so,ow,away⟩ := old
    have X' : Causes h s E' M J D A := by
      intro n o t w d so ow wE away
      refine (X d so ow (wE.trans EE) away).resolve_left fun thin => ?_
      have := G.late so ow d away
      have := (W.short d).2.1
      exact none w wE (by linarith) ⟨n,t,d,thin.1,thin.2,by linarith,by linarith⟩
    have H := F.half EE X'
    exact .inr (toll_paid W G (T.shorter EE) H (F'.half EE H.toCore.flip.cause) size low (EE.trans top) d so ow away far)
  by_cases bad : ∃ w, Bad w
  swap
  · push Not at bad
    have quiet' {n : ℤ} {t w : ℝ} (d : D n t w) (far : w+18000*h ≤ E) := quiet (E':=E-5900*h) (by linarith)
      (fun w _ _ => bad w) (by linarith) d (by linarith)
    by_cases ex : ∃ n t w z, D n t w ∧ z ≤ w+11300*h ∧ ∀ y t' w', D y t' w' → ¬z < w'
    · obtain ⟨n₀,t₀,w₀,Z,d₀,near₀,none⟩ := ex
      refine ⟨Z,fun {n t w} d far => (quiet' d far).imp_right (Or.imp_right ?_)⟩
      rintro ⟨z,-,zw,none'⟩
      have a := not_lt.mp (none _ _ _ d)
      have b := not_lt.mp (none' _ _ _ d₀)
      exact ⟨by linarith,by linarith⟩
    refine ⟨0,fun {n t w} d far => (quiet' d far).imp_right (Or.imp_right ?_)⟩
    rintro ⟨z,-,zw,none'⟩
    exact (ex ⟨n,t,w,z,d,zw,none'⟩).elim
  let Q := Ev.filter Bad
  have mem {w} (b : Bad w) : w ∈ Q := by
    obtain ⟨n,t,d,rest⟩ := id b
    exact Finset.mem_filter.mpr ⟨(W.short d).2.2.1,b⟩
  obtain ⟨β,hβ,least⟩ := Finset.exists_min_image Q id (bad.imp fun w b => mem b)
  obtain ⟨-,n₀,t₀,d₀,bare,short,late,room⟩ := Finset.mem_filter.mp hβ
  obtain ⟨Ln,nR⟩ := F.band d₀
  have t₀β := (W.short d₀).1
  have cap : ((R-1-n₀).toNat:ℝ)*(272*h) ≤ 21*(272*h) := by
    have : ((R-1-n₀).toNat:ℝ) ≤ 21 := by exact_mod_cast (show (R-1-n₀).toNat ≤ 21 by omega)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have fate := crumble W G T F F' K low top (R-1-n₀).toNat (n:=n₀) (by omega) Ln short d₀ late bare (by linarith)
  refine ⟨β,fun {n t w} d far => ?_⟩
  rcases lt_or_ge (w+11500*h) β with before|after
  · refine (quiet (E':=β-h) (by linarith) (fun w' a _ b => ?_) (by linarith) d (by linarith)).imp_right (Or.imp_right ?_)
    · have := least w' (mem b)
      simp only [id] at this
      linarith
    rintro ⟨z,-,zw,none⟩
    exact (none _ _ _ d₀ (by linarith)).elim
  rcases le_or_gt w (β+29000*h) with near₀|gone
  · exact .inr (.inr ⟨near₀,by linarith⟩)
  rcases fate with ⟨t₁,s₁,d₁,p,q⟩|⟨z,p,q,none⟩
  swap
  · exact (none _ _ _ d (by linarith)).elim
  by_cases old : ∀ u, s ≤ u → u < w → M n u
  · exact .inl old
  push Not at old
  obtain ⟨o,so,ow,away⟩ := old
  have V := wall_of_gone W G T F F' K low top LR (W.short d₁).2.2.2 (by linarith) d₁
  rcases wall_toll W G V (F.shorter (by linarith)) (fun a b c e => X a b c (by linarith)) low (by linarith) size d so ow away
    (by linarith) with g|g
  · linarith
  exact .inr (.inl g)
end
end Gacs.Paper.Frontier.Front
