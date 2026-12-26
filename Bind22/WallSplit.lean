module

public import Bind22.TollEndB
public import Bind22.WallSink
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

/-! The two cases of the count. Once every stay is tied to an end, either the last 22 pitches stand linked to the wall, or
within 5800 dwells the last pitch is gone or the row is closed for good. In the second case the block of old members
shrinks as in `sink_quiet`. Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s σ s₁ E F₀ P : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

section
variable (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
  (F : Frame L R h s E M J D A B C)
  (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
  (K : WallEnd L R h s E M J C) (low : z₀ ≤ s) (top : E ≤ z₁)
include W T G F F' K low top

/-- From a date on at which the last pitch is gone, every refill is tied through to the lip and no birth comes from the
right. -/
theorem wall_base (LR : L < R) (dead : ¬M (R-1) s₁) (ss : s ≤ s₁) : Wall L R s₁ s₁ (E-31*h) M J C := by
  have pos := W.pos
  have closed {y : ℝ} (sy : s₁ ≤ y) (yE : y+30*h ≤ E) (m : M (R-1) y) :
      ∀ u, y ≤ u → u ≤ E → ∀ m, L ≤ m → m ≤ R → J m u := by
    obtain ⟨b,sb,by',all,none⟩ := seal_end W G T F F' K low LR dead ss sy yE m
    exact fun u yu uE => W.shut_ties (by linarith) (by linarith) (by linarith) all none
  constructor
  · intro n o y z Ln nR so oy yz sz zE away stay u yu uz
    rcases T Ln nR (ss.trans (so.trans oy)) yz (by linarith) stay with g|g
    swap
    · exact g u yu uz
    have := closed (so.trans oy) (by linarith) ((K.tip _).mp (g y le_rfl yz R nR le_rfl)) u yu (by linarith)
    exact fun m a c => this m a (by omega)
  intro n b z Ln nR sb bz sz zE stay new kid
  have nR' : n+1 < R := by
    by_contra! no
    exact K.shallow (n:=n) (b:=b) (by omega) kid
  obtain ⟨-,y,p,q,no,rgt⟩ := kid_right W T F (l:=s₁) Ln nR' (ss.trans_lt sb) (by linarith) kid new ss sb
  have := closed p (by linarith) ((K.tip _).mp (rgt y le_rfl (by linarith) R nR' le_rfl)) y le_rfl (by linarith) n Ln nR.le
  exact no (W.ends this).2

omit W G F F' low top in
theorem held_base (dead : ¬M (R-1) s₁) (ss : s ≤ s₁) (E' : ℝ) (EE : E' ≤ E) : Held L R s₁ E' M J := by
  intro n z Ln nR sz zE stay
  refine (T Ln nR ss sz (zE.trans EE) stay).resolve_left fun g => dead ?_
  exact (K.tip _).mp (g s₁ le_rfl sz R nR le_rfl)

/-- The first member of a short row at the wall, open on its left, falls: the row crumbles to the last pitch or closes. -/
theorem short_fall {n : ℤ} {u v : ℝ} (Ln : L < n) (nR : n < R) (near : R ≤ n+21) (su : s+47*h ≤ u)
    (room : u+5790*h ≤ E) (here : M n u) (bare : ¬J n u) (uv : u ≤ v) (vu : v ≤ u+271*h) (no : ¬M n v) :
    (∃ s₁, u ≤ s₁ ∧ s₁ ≤ u+5720*h ∧ ¬M (R-1) s₁) ∨ ∃ z, u ≤ z ∧ z ≤ u+5720*h ∧ ∀ y t w, D y t w → ¬z < w := by
  have pos := W.pos
  obtain ⟨t,w,d,uw,wv,keep⟩ := F.gone Ln.le nR (by linarith) uv (by linarith) here no
  obtain ⟨tw,wt,-,-⟩ := W.short d
  have bare' : ¬J n t := by
    intro g
    rcases le_total t u with tu|ut
    · rcases T Ln.le nR (by linarith) tu (by linarith) (fun x a c => F.stay d x a (c.trans_lt uw)) with r|l
      · exact W.last d ⟨g,r t le_rfl tu (n+1) (by omega) (by omega)⟩
      exact bare (l u tu le_rfl n Ln.le le_rfl)
    rcases T Ln.le nR (by linarith) ut (by linarith) (fun x a c => keep x a (c.trans_lt tw)) with r|l
    · exact W.last d ⟨g,r t ut le_rfl (n+1) (by omega) (by omega)⟩
    exact bare (l u le_rfl ut n Ln.le le_rfl)
  have cap : ((R-1-n).toNat:ℝ)*(272*h) ≤ 20*(272*h) := by
    have : ((R-1-n).toNat:ℝ) ≤ 20 := by exact_mod_cast (show (R-1-n).toNat ≤ 20 by omega)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rcases crumble_end W G T F F' K low top (R-1-n).toNat (n:=n) (by omega) Ln.le (by omega) d (by linarith) bare'
    (by linarith) with ⟨t₁,s₁,d₁,a,c⟩|⟨z,a,c,none⟩
  · exact .inl ⟨s₁,by linarith,by linarith,(W.short d₁).2.2.2⟩
  exact .inr ⟨z,by linarith,by linarith,none⟩

omit G top in
/-- While that member stands, a link on its left whose other end stays four dwells closes the row for good. -/
theorem close_up {n : ℤ} {u z : ℝ} (Ln : L < n) (nR : n < R) (near : R ≤ n+21) (su : s+47*h ≤ u) (room : u+300*h ≤ E)
    (all : ∀ v, u ≤ v → v ≤ u+271*h → M n v) (bare : ¬J n u) (rgt : right J R n u) (uz : u ≤ z) (zu : z ≤ u+267*h)
    (link : J n z) (on : ∀ v, z ≤ v → v ≤ z+4*h → M (n-1) v) :
    ∃ y, u ≤ y ∧ y ≤ z ∧ ∀ x t w, D x t w → ¬y < w := by
  have pos := W.pos
  have rgt' := (T (n:=n) (y:=u) (z:=u+271*h) Ln.le nR (by linarith) (by linarith) (by linarith) all).resolve_right
    (fun g => bare (g u le_rfl (by linarith) n Ln.le le_rfl))
  have beyond (x : ℤ) (nx : n ≤ x) (xR : x < R) (v) (uv : u ≤ v) (vu : v ≤ u+271*h) : M x v := by
    rcases nx.eq_or_lt with rfl|a
    · exact all v uv vu
    exact (W.ends (rgt' v uv vu x a xR.le)).2
  -- the row on the left is tied to the lip at z
  have shut_at (g : ∀ v, z ≤ v → v ≤ z+4*h → left J L (n-1) v) : ∃ y, u ≤ y ∧ y ≤ z ∧ ∀ x t w, D x t w → ¬y < w := by
    refine ⟨z,uz,le_rfl,W.shut F.band (by linarith) (fun m Lm mR => ?_) (fun x Lx xR v zv vz => ?_)⟩
    · rcases (show m ≤ n-1 ∨ m = n ∨ n < m by omega) with e|rfl|e
      · exact g z le_rfl (by linarith) m Lm e
      · exact link
      exact rgt' z uz (by linarith) m e mR
    rcases (show x ≤ n-1 ∨ n ≤ x by omega) with e|e
    · exact (W.ends (g v (by linarith) (by linarith) x Lx e)).2
    exact beyond x e xR v (by linarith) (by linarith)
  by_cases stood : ∀ v, u ≤ v → v ≤ z → M (n-1) v
  · rcases T (n:=n-1) (y:=u) (z:=z+4*h) (by omega) (by omega) (by linarith) (by linarith) (by linarith)
      (fun v p q => (le_total v z).elim (stood v p) fun e => on v e q) with g|g
    · exact (bare (g u le_rfl (by linarith) n (by omega) nR.le)).elim
    exact shut_at fun v p q => g v (uz.trans p) q
  push Not at stood
  obtain ⟨o,uo,oz,no⟩ := stood
  obtain ⟨b,ob,bz,run,new,side⟩ := F.born (n:=n-1) (by omega) (by omega) (by linarith) oz (by linarith) no
    (on z le_rfl (by linarith))
  have kid := side.resolve_right (K.shallow (by omega))
  obtain ⟨tie,y₀,p,q,no₀,lft⟩ := kid_left W T F' (l:=max o (b-h)) (by omega) (by omega) (by linarith) (by linarith)
    kid new ((show s ≤ o by linarith).trans (le_max_left _ _)) (max_lt ob (by linarith))
  have p₁ := (le_max_left o (b-h)).trans p
  have p₂ := (le_max_right o (b-h)).trans p
  have stay (v) (bv : b ≤ v) (vz : v ≤ z+4*h) : M (n-1) v := (le_total v z).elim (run v bv) fun e => on v e vz
  rcases T (n:=n-1) (y:=b) (z:=z+4*h) (by omega) (by omega) (by linarith) (by linarith) (by linarith) stay with g|g
  swap
  · exact shut_at fun v p q => g v (bz.trans p) q
  refine ⟨b,by linarith,bz,W.shut F.band (by linarith) (fun m Lm mR => ?_) (fun x Lx xR v bv vb => ?_)⟩
  · rcases (show m ≤ n-1-1 ∨ m = n-1 ∨ n-1 < m by omega) with e|rfl|e
    · exact lft b q.le (by linarith) m Lm e
    · exact tie
    exact g b le_rfl (by linarith) m e mR
  rcases (show x ≤ n-1-1 ∨ x = n-1 ∨ n ≤ x by omega) with e|rfl|e
  · exact (W.ends (lft v (by linarith) (by linarith) x Lx e)).2
  · exact stay v bv.le (by linarith)
  exact beyond x e xR v (by linarith) (by linarith)

/-- As `short_row`, when the pitch on the left has just been lost: its refill comes after 87 dwells and stays 255, so it
is there when the member needs its link. -/
theorem short_row_lost {n : ℤ} {t u : ℝ} (Ln : L < n) (nR : n < R) (near : R ≤ n+21) (su : s+47*h ≤ u)
    (room : u+5790*h ≤ E) (here : M n u) (rgt : right J R n u) (d : D (n-1) t u) :
    (∃ s₁, u ≤ s₁ ∧ s₁ ≤ u+5720*h ∧ ¬M (R-1) s₁) ∨ ∃ z, u ≤ z ∧ z ≤ u+5720*h ∧ ∀ y t w, D y t w → ¬z < w := by
  have pos := W.pos
  obtain ⟨tu,ut,-,no⟩ := W.short d
  have bare : ¬J n u := fun g => no (W.ends g).1
  by_cases all : ∀ v, u ≤ v → v ≤ u+271*h → M n v
  swap
  · push Not at all
    obtain ⟨v,uv,vu,no⟩ := all
    exact short_fall W G T F F' K low top Ln nR near su room here bare uv vu no
  obtain ⟨z,uz,zu,link⟩ := K.purge (n:=n) Ln.le nR near (by linarith) (by linarith) all
  have beside := (W.ends link).1
  obtain ⟨b,ub,bz,run,new,-⟩ := F.born (n:=n-1) (by omega) (by omega) (by linarith) uz (by linarith) no beside
  have far := W.back (y:=n-1) (by omega) (by omega) (show z₀ ≤ t by linarith) tu.le ub.le (by linarith)
    (W.held d t (by linarith) le_rfl) no (run b le_rfl bz)
  obtain ⟨y₀,p,q,no₀⟩ := new (b-h) (by linarith)
  obtain ⟨y,a,c,none⟩ := close_up W T F F' K low Ln nR near su (by linarith) all bare rgt uz zu link (fun v zv vz => by
    by_contra gone
    obtain ⟨t',w',d',a',c',-⟩ := F.gone (by omega) (by omega) (by linarith) zv (by linarith) beside gone
    have late := G.late (o:=y₀) (by linarith) (by linarith) d' no₀
    linarith)
  exact .inr ⟨y,a,by linarith,none⟩

/-- A short row at the wall that is open on its left loses its last pitch soon, or the row is closed for good. -/
theorem short_row {n : ℤ} {u : ℝ} (Ln : L < n) (nR : n < R) (near : R ≤ n+21) (su : s+47*h ≤ u)
    (room : u+6070*h ≤ E) (here : M n u) (rgt : right J R n u) (bare : ¬J n u) :
    (∃ s₁, u ≤ s₁ ∧ s₁ ≤ u+6000*h ∧ ¬M (R-1) s₁) ∨ ∃ z, u ≤ z ∧ z ≤ u+6000*h ∧ ∀ y t w, D y t w → ¬z < w := by
  have pos := W.pos
  by_cases all : ∀ v, u ≤ v → v ≤ u+271*h → M n v
  swap
  · push Not at all
    obtain ⟨v,uv,vu,no⟩ := all
    rcases short_fall W G T F F' K low top Ln nR near su (by linarith) here bare uv vu no with ⟨z,a,c,x⟩|⟨z,a,c,x⟩
    · exact .inl ⟨z,a,by linarith,x⟩
    exact .inr ⟨z,a,by linarith,x⟩
  obtain ⟨z,uz,zu,link⟩ := K.purge (n:=n) Ln.le nR near (by linarith) (by linarith) all
  by_cases on : ∀ v, z ≤ v → v ≤ z+4*h → M (n-1) v
  · obtain ⟨y,a,c,none⟩ := close_up W T F F' K low Ln nR near su (by linarith) all bare rgt uz zu link on
    exact .inr ⟨y,a,by linarith,none⟩
  push Not at on
  obtain ⟨v,zv,vz,no⟩ := on
  obtain ⟨t,w,d,a,c,-⟩ := F.gone (n:=n-1) (by omega) (by omega) (by linarith) zv (by linarith) (W.ends link).1 no
  have rgt' := (T (n:=n) (y:=u) (z:=u+271*h) Ln.le nR (by linarith) (by linarith) (by linarith) all).resolve_right
    (fun g => bare (g u le_rfl (by linarith) n Ln.le le_rfl))
  rcases short_row_lost W G T F F' K low top Ln nR near (show s+47*h ≤ w by linarith) (by linarith)
    (all w (by linarith) (by linarith)) (rgt' w (by linarith) (by linarith)) d with ⟨x,p,q,g⟩|⟨x,p,q,g⟩
  · exact .inl ⟨x,by linarith,by linarith,g⟩
  exact .inr ⟨x,by linarith,by linarith,g⟩

/-- The two cases. -/
theorem stub_or_gone (LR : L < R) (sσ : s+h ≤ σ) (room : σ+6120*h ≤ E) :
    Stub L R h σ J ∨ (∃ s₁, σ ≤ s₁ ∧ s₁ ≤ σ+6050*h ∧ ¬M (R-1) s₁) ∨
      ∃ z, σ ≤ z ∧ z ≤ σ+6050*h ∧ ∀ y t w, D y t w → ¬z < w := by
  have pos := W.pos
  by_cases stub : Stub L R h σ J
  · exact .inl stub
  right
  unfold Stub at stub
  push Not at stub
  obtain ⟨m,Lm,near,mR,u,a,c,no⟩ := stub
  by_cases last : M (R-1) u
  swap
  · exact .inl ⟨u,by linarith,by linarith,last⟩
  have ends : J R u := (K.tip u).mpr last
  have lt : m < R := by
    rcases mR.eq_or_lt with rfl|g
    · exact (no ends).elim
    exact g
  let S := (Finset.Ico m R).filter fun n => right J R n u
  have some₁ : S.Nonempty := ⟨R-1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,fun x p q => by
    obtain rfl : x = R := by omega
    exact ends⟩⟩
  obtain ⟨n,hn,least⟩ := Finset.exists_min_image S id some₁
  obtain ⟨range,rgt⟩ := Finset.mem_filter.mp hn
  obtain ⟨mn,nR⟩ := Finset.mem_Ico.mp range
  have bare : ¬J n u := by
    intro g
    rcases mn.eq_or_lt with rfl|e
    · exact no g
    have := least (n-1) (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,fun x p q => by
      rcases (show x = n ∨ n < x by omega) with rfl|i
      · exact g
      exact rgt x i q⟩)
    simp only [id] at this
    omega
  have here : M n u := by
    have := (W.ends (rgt (n+1) (by omega) (by omega))).1
    rwa [add_sub_cancel_right] at this
  rcases short_row W G T F F' K low top (n:=n) (by omega) nR (by omega) (show s+47*h ≤ u by linarith) (by linarith)
    here rgt bare with ⟨s₁,p,q,dead⟩|⟨z,p,q,none⟩
  · exact .inl ⟨s₁,by linarith,by linarith,dead⟩
  exact .inr ⟨z,by linarith,by linarith,none⟩

/-- When the last 22 pitches do not stand linked, the losses end within the sinkPrice of the fall. -/
theorem gone_quiet (X : EndCauses R h s E M J D A) (LR : L < R) (size : R ≤ L+42)
    (sσ : s+h ≤ σ) (P0 : 0 ≤ P) (fair : F₀+12100*h ≤ E) (stub : ¬Stub L R h σ J)
    (fill : ∀ x (k : ℕ), s ≤ x → x+P*k*h ≤ F₀ → (∀ n, L ≤ n → n < R-k → M n x) →
      (∀ n t w, D n t w → x < w → ¬w ≤ x+P*k*h) → M (R-1) (x+P*k*h))
    (room : σ+6050*h+sinkPrice P (R-L).toNat 1*h ≤ F₀) :
    ∃ y, σ ≤ y ∧ y ≤ σ+6050*h+sinkPrice P (R-L).toNat 1*h ∧ ∀ n t w, D n t w → ¬y < w := by
  have pos := W.pos
  have p0 := mul_nonneg (sinkPrice_pos P0 (R-L).toNat 1) pos.le
  rcases (stub_or_gone W G T F F' K low top LR sσ (by linarith)).resolve_left stub with ⟨s₁,a,c,dead⟩|⟨z,a,c,none⟩
  swap
  · exact ⟨z,a,by linarith,none⟩
  have ss : s ≤ s₁ := by linarith
  have V := wall_base W G T F F' K low top LR dead ss
  have G' : Slow h s₁ M D := ⟨fun p q d no => G.late (ss.trans p) q d no⟩
  have H := (F.later ss).shorter (show E-31*h ≤ E by linarith)
  have X' : EndCauses R h s₁ (E-31*h) M J D A := fun d so ow wE no => X d (ss.trans so) ow (by linarith) no
  have one : (R-L-((R-L-1).toNat:ℕ)).toNat = 1 := by omega
  obtain ⟨y,p,q,none⟩ := sink_quiet W G' V H X' (held_base T K dead ss _ (by linarith)) (low.trans ss) (by linarith) size
    LR P0 K.tip dead (F:=F₀) (by linarith) (fun x k sx => fill x k (ss.trans sx)) (R-L-1).toNat (x:=s₁) le_rfl (by omega)
    (fun n Ln nR old => by
      by_contra! g
      obtain rfl : n = R-1 := by omega
      exact dead (old s₁ le_rfl le_rfl)) (by rw [one]; linarith)
  rw [one] at q
  exact ⟨y,a.trans p,by linarith,none⟩
end
end
end Gacs.Paper.Frontier.Front
