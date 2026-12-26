module

public import Bind22.TollEndA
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

/-! The last 22 pitches of a band at the wall need no marks. If they stand linked through to the wall at the start, the
first of them to be lost is the lowest one, open on its left: that is the collapse, and `crumble_end` then takes the
whole row to the wall or closes the hole for good. So a loss there of a member that stood since the start lies in the
window of Z. The pitch R-23 is different: its right neighbour may give it a new member, so its first loss is like that
of any pitch further left. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s s₁ E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

/-- The last 22 pitches are linked to each other and to the wall, over one dwell that ends at s+47h. -/
def Stub (L R : ℤ) (h s : ℝ) (J : ℤ → ℝ → Prop) : Prop :=
  ∀ m, L < m → R < m+22 → m ≤ R → ∀ u, s+46*h ≤ u → u ≤ s+47*h → J m u

/-- The first loss among the last 22 pitches is that of the lowest one, open on its left. -/
theorem first_stub (W : World L R h z₀ z₁ M J D Ev) (F : Frame L R h s E M J D A B C) (stub : Stub L R h s J)
    (low : z₀ ≤ s) {n : ℤ} {t w : ℝ} (d : D n t w) (near : R ≤ n+22) (sw : s+47*h < w) (top : w ≤ z₁) :
    ∃ n' t' w', D n' t' w' ∧ R ≤ n'+22 ∧ w' ≤ w ∧ s+47*h < w' ∧ ¬J n' t' ∧ s+46*h ≤ t' ∧
      ∀ m, R ≤ m+22 → L ≤ m → n' ≤ m := by
  have pos := W.pos
  let P (w' : ℝ) : Prop := s+47*h < w' ∧ ∃ n t, D n t w' ∧ R ≤ n+22
  let Q := Ev.filter P
  have mem {w'} (b : P w') : w' ∈ Q := by
    obtain ⟨-,n,t,d,-⟩ := id b
    exact Finset.mem_filter.mpr ⟨(W.short d).2.2.1,b⟩
  obtain ⟨β,hβ,least⟩ := Finset.exists_min_image Q id ⟨w,mem ⟨sw,n,t,d,near⟩⟩
  obtain ⟨-,sβ,n',t',d',near'⟩ := Finset.mem_filter.mp hβ
  have βw : β ≤ w := least w (mem ⟨sw,n,t,d,near⟩)
  obtain ⟨Ln,nR⟩ := F.band d'
  obtain ⟨tw,wt,-,-⟩ := W.short d'
  have links (m : ℤ) (Lm : L < m) (Rm : R < m+22) (mR : m ≤ R) (u : ℝ) (su : s+46*h ≤ u) (uβ : u < β) : J m u := by
    rcases le_or_gt u (s+47*h) with g|g
    · exact stub m Lm Rm mR u su g
    by_contra no
    obtain ⟨y,t₂,w₂,hy,-,-,d₂,a,c⟩ := W.cut (m:=m) Lm.le mR (show z₀ ≤ s+47*h by linarith) g.le (by linarith)
      (stub m Lm Rm mR _ (by linarith) le_rfl) no
    have := least w₂ (mem ⟨a,y,t₂,d₂,by omega⟩)
    simp only [id] at this
    linarith
  have open' : ¬J n' t' := fun g =>
    W.last d' ⟨g,links (n'+1) (by omega) (by omega) (by omega) t' (by linarith) tw⟩
  refine ⟨n',t',β,d',near',βw,sβ,open',by linarith,fun m Rm Lm => ?_⟩
  by_contra! lt
  exact open' (links n' (by omega) (by omega) nR.le t' (by linarith) tw)

section
variable (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
  (F : Frame L R h s E M J D A B C)
  (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
  (K : WallEnd L R h s E M J C) (low : z₀ ≤ s) (top : E ≤ z₁)
include W T G F F' K low top

/-- `crumble_end` with the fate of the whole row: every pitch from n to the wall is lost, or the hole closes for good. -/
theorem crumble_end' (i : ℕ) : ∀ {n : ℤ} {t w : ℝ}, n = R-1-i → L ≤ n → R ≤ n+22 → D n t w → s+46*h ≤ t → ¬J n t →
    w+i*(272*h)+40*h ≤ E →
    (∃ t₁ s₁, D (R-1) t₁ s₁ ∧ w ≤ s₁ ∧ s₁ ≤ w+i*(272*h) ∧
      ∀ m, n ≤ m → m < R → ∃ t' w', D m t' w' ∧ w ≤ w' ∧ w' ≤ w+i*(272*h)) ∨
      ∃ z, w ≤ z ∧ z ≤ w+i*(272*h) ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
  have pos := W.pos
  induction i with
  | zero =>
    intro n t w hn Ln _ d _ _ _
    obtain rfl : n = R-1 := by simpa using hn
    exact .inl ⟨t,w,d,le_rfl,by simp,fun m a c => by
      obtain rfl : m = R-1 := by omega
      exact ⟨t,w,d,le_rfl,by simp⟩⟩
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
        ⟨t₁,s₁,d₁,a,c,all'⟩|⟨z,a,c,rest⟩
      · refine .inl ⟨t₁,s₁,d₁,by linarith,by linarith,fun m nm mR => ?_⟩
        rcases (show m = n ∨ n+1 ≤ m by omega) with rfl|g
        · exact ⟨t,w,d,le_rfl,by linarith⟩
        obtain ⟨t₂,w₂,d₂,a₂,c₂⟩ := all' m g mR
        exact ⟨t₂,w₂,d₂,by linarith,by linarith⟩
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

/-- The charge with the date Z and the fate of the last 22 pitches, counted from s+47h. -/
theorem wall_stub_core (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (F : Frame L R h s E M J D A B C)
    (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
    (X : EndCauses R h s E M J D A) (K : WallEnd L R h s E M J C) (LR : L < R) (size : R ≤ L+42)
    (low : z₀ ≤ s) (top : E ≤ z₁) (stub : Stub L R h s J) :
    ∃ Z : ℝ, EndDate R h s E M D Z ∧ (∀ {n t w}, D n t w → w+18000*h ≤ E →
      (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h)) ∧
      ∀ {n t w}, D n t w → R ≤ n+22 → s+47*h < w → w+18000*h ≤ E → (∀ u, s+47*h ≤ u → u < w → M n u) →
        w ≤ Z+5712*h ∧ Z ≤ w+5712*h := by
  have pos := W.pos
  have head {n : ℤ} {t w : ℝ} (d : D n t w) (near : R ≤ n+22) (sw : s+47*h < w) (wE : w ≤ E) :=
    first_stub W F stub low d near sw (wE.trans top)
  let Bad (w : ℝ) : Prop := ∃ n t, D n t w ∧ ¬J n t ∧ R ≤ n+22 ∧ s+46*h ≤ t ∧ w+5900*h ≤ E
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
    have vain {n : ℤ} {t w : ℝ} (d : D n t w) (near : R ≤ n+22) (sw : s+47*h < w) (far : w+18000*h ≤ E) : False := by
      obtain ⟨n',t',w',d',near',ww,-,bare',late',-⟩ := head d near sw (by linarith)
      exact bad w' ⟨n',t',d',bare',near',late',by linarith⟩
    by_cases ex : ∃ n t w z, D n t w ∧ z ≤ w+11300*h ∧ ∀ y t' w', D y t' w' → ¬z < w'
    · obtain ⟨n₀,t₀,w₀,Z,d₀,near₀,none⟩ := ex
      refine ⟨Z,.inl fun n t w d _ => none n t w d,fun {n t w} d far => (quiet' d far).imp_right (Or.imp_right ?_),
        fun {n t w} d near sw far _ => (vain d near sw far).elim⟩
      rintro ⟨z,-,zw,none'⟩
      have a := not_lt.mp (none _ _ _ d)
      have b := not_lt.mp (none' _ _ _ d₀)
      exact ⟨by linarith,by linarith⟩
    refine ⟨E,.inl fun n t w d far => by linarith,fun {n t w} d far => (quiet' d far).imp_right (Or.imp_right ?_),
      fun {n t w} d near sw far _ => (vain d near sw far).elim⟩
    rintro ⟨z,-,zw,none'⟩
    exact (ex ⟨n,t,w,z,d,zw,none'⟩).elim
  let Q := Ev.filter Bad
  have mem {w} (b : Bad w) : w ∈ Q := by
    obtain ⟨n,t,d,rest⟩ := id b
    exact Finset.mem_filter.mpr ⟨(W.short d).2.2.1,b⟩
  obtain ⟨β,hβ,least⟩ := Finset.exists_min_image Q id (bad.imp fun w b => mem b)
  obtain ⟨-,n₁,t₁,d₁,bare₁,short₁,late₁,room⟩ := Finset.mem_filter.mp hβ
  have sβ : s+47*h < β := by
    by_contra! g
    obtain ⟨L₁,R₁⟩ := F.band d₁
    have := (W.short d₁).1
    have here := (W.ends (stub (n₁+1) (by omega) (by omega) (by omega) β (by linarith) g)).1
    rw [add_sub_cancel_right] at here
    exact (W.short d₁).2.2.2 here
  obtain ⟨n₀,t₀,w₀,d₀,short,w₀β,sw₀,bare,late,lowest⟩ := head d₁ short₁ sβ (by linarith)
  obtain rfl : β = w₀ := by
    have := least w₀ (mem ⟨n₀,t₀,d₀,bare,short,late,by linarith⟩)
    simp only [id] at this
    linarith
  obtain ⟨Ln,nR⟩ := F.band d₀
  have t₀β := (W.short d₀).1
  have cap : ((R-1-n₀).toNat:ℝ)*(272*h) ≤ 21*(272*h) := by
    have : ((R-1-n₀).toNat:ℝ) ≤ 21 := by exact_mod_cast (show (R-1-n₀).toNat ≤ 21 by omega)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have fate := crumble_end' W G T F F' K low top (R-1-n₀).toNat (n:=n₀) (by omega) Ln short d₀ late bare (by linarith)
  have main (Z : ℝ) (lo : β ≤ Z) (hi : Z ≤ β+5712*h)
      (far' : ∀ {n : ℤ} {t w : ℝ}, D n t w → w+18000*h ≤ E → β+29000*h < w → (∀ u, s ≤ u → u < w → M n u) ∨
        (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h)) :
      ∀ {n : ℤ} {t w : ℝ}, D n t w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) ∨
        (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
        (w ≤ Z+29000*h ∧ Z ≤ w+22700*h) := by
    intro n t w d far
    rcases lt_or_ge (w+11500*h) β with before|after
    · refine (quiet (E':=β-h) (by linarith) (fun w' a _ b => ?_) (by linarith) d (by linarith)).imp_right
        (Or.imp_right ?_)
      · have := least w' (mem b)
        simp only [id] at this
        linarith
      rintro ⟨z,-,zw,none⟩
      exact (none _ _ _ d₀ (by linarith)).elim
    rcases le_or_gt w (β+29000*h) with near₀|gone
    · exact .inr (.inr ⟨by linarith,by linarith⟩)
    rcases far' d far gone with g|g
    · exact .inl g
    exact .inr (.inl g)
  have after {n : ℤ} {t w : ℝ} (d : D n t w) (near : R ≤ n+22) (sw : s+47*h < w) (far : w+18000*h ≤ E) : β ≤ w := by
    obtain ⟨n',t',w',d',near',ww,-,bare',late',-⟩ := head d near sw (by linarith)
    have := least w' (mem ⟨n',t',d',bare',near',late',by linarith⟩)
    simp only [id] at this
    linarith
  rcases fate with ⟨t₁,s₁,d₁,p,q,all⟩|⟨z,p,q,none⟩
  swap
  · refine ⟨z,.inl fun n t w d _ => none n t w d,main z p (by linarith) fun d _ gone =>
      (none _ _ _ d (by linarith)).elim,fun {n t w} d near sw far _ => ?_⟩
    have := after d near sw far
    have := not_lt.mp (none _ _ _ d)
    exact ⟨by linarith,by linarith⟩
  have dead := (W.short d₁).2.2.2
  have ss : s ≤ s₁ := by linarith
  refine ⟨s₁,.inr ⟨ss,⟨t₁,d₁⟩,dead,fun y sy yE m n t w d yw => ?_⟩,main s₁ p (by linarith) fun {n t w} d far gone => ?_,
    fun {n t w} d near sw far stay => ?_⟩
  rotate_right
  · have ge := after d near sw far
    obtain ⟨t₂,w₂,d₂,a₂,c₂⟩ := all n (lowest n near (F.band d).1) (F.band d).2
    have : w ≤ w₂ := by
      by_contra! lt
      exact (W.short d₂).2.2.2 (stay w₂ (by linarith) lt)
    exact ⟨by linarith,by linarith⟩
  · obtain ⟨b,-,by',-,none⟩ := seal_end W G T F F' K low LR dead ss sy yE m
    exact none n t w d (by linarith)
  by_cases old : ∀ u, s ≤ u → u < w → M n u
  · exact .inl old
  push Not at old
  obtain ⟨o,so,ow,away⟩ := old
  have V := wall_gone W G T F F' K low top LR dead ss d₁
  rcases wall_toll W G V (F.shorter (by linarith)) (fun a b c e => X a b c (by linarith)) low (by linarith) size d so ow away
    (by linarith) with g|g
  · linarith
  exact .inr g


/-- The charge for the losses of a band at an end whose last 22 pitches stand linked at s+47h: a loss there of a member
that stood since s+47h comes within the window of Z. So only the other pitches need a mark. -/
theorem wall_stub_toll (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (F : Frame L R h s E M J D A B C)
    (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
    (X : EndCauses R h s E M J D A) (K : WallEnd L R h s E M J C) (LR : L < R) (size : R ≤ L+42)
    (low : z₀ ≤ s) (top : E ≤ z₁) (stub : Stub L R h s J) :
    ∃ Z : ℝ, EndDate R h s E M D Z ∧ (∀ {n t w}, D n t w → w+18000*h ≤ E →
      (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h)) ∧
      ∀ {n t w}, D n t w → R ≤ n+22 → s < w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) →
        s+47*h < w ∧ w ≤ Z+5712*h ∧ Z ≤ w+5712*h := by
  have pos := W.pos
  obtain ⟨Z,date,toll,rest⟩ := wall_stub_core W G T F F' X K LR size low top stub
  refine ⟨Z,date,toll,fun {n t w} d near sw far stay => ?_⟩
  have late : s+47*h < w := by
    by_contra! g
    obtain ⟨Ln,nR⟩ := F.band d
    have here := (W.ends (stub (n+1) (by omega) (by omega) (by omega) (s+47*h) (by linarith) le_rfl)).1
    rw [add_sub_cancel_right] at here
    have := W.back Ln nR low sw.le g (by linarith) (stay s le_rfl sw) (W.short d).2.2.2 here
    linarith
  exact ⟨late,rest d near late far fun u a c => stay u (by linarith) c⟩
end
end Gacs.Paper.Frontier.Front
