module

public import Short22.EndFront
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

/-! Every member of a band of any width is tied through to one end for as long as it lives, once every member reached an
end for 65 dwells. The reach at the start comes from a narrow part of the band: the rest stands and is linked.
Pure combinatorics of dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R P Q : ℤ} {h z₀ z₁ s E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}

/-- A part of a band is a band while its two neighbours stand. -/
theorem World.part (W : World L R h z₀ z₁ M J D Ev) (LP : L ≤ P) (QR : Q ≤ R) (low : z₀ ≤ s) (top : E ≤ z₁)
    (outL : L < P → ∀ z, s ≤ z → z ≤ E → M (P-1) z) (outR : Q < R → ∀ z, s ≤ z → z ≤ E → M Q z) :
    World P Q h s E M J (fun y t w => D y t w ∧ w ≤ E) Ev where
  pos := W.pos
  cut := by
    intro m z z' a b c d e on off
    obtain ⟨y,t,w,hy,l,r,hD,i,k⟩ := W.cut (LP.trans a) (b.trans QR) (low.trans c) d (e.trans top) on off
    have away := (W.short hD).2.2.2
    refine ⟨y,t,w,hy,?_,?_,⟨hD,k.trans e⟩,i,k⟩
    · by_contra! g
      obtain rfl : y = P-1 := by omega
      exact away (outL (by omega) w (c.trans i.le) (k.trans e))
    by_contra! g
    obtain rfl : y = Q := by omega
    exact away (outR (by omega) w (c.trans i.le) (k.trans e))
  short := fun h => W.short h.1
  held := fun h => W.held h.1
  wide := fun h => W.wide h.1
  last := fun h => W.last h.1
  born := by
    intro x E' a b c d m no
    obtain ⟨g,gE,run,new,why⟩ := W.born (LP.trans a) (b.trans_le QR) (by linarith) (d.trans top) m no
    exact ⟨g,gE,run,new,why.imp (fun k => ⟨k.1,fun lt => k.2 (by omega)⟩) (fun k => ⟨k.1,fun lt => k.2 (by omega)⟩)⟩
  stop := fun h => h.2
  ends := fun h => W.ends h
  back := fun a b c d e f g => W.back (LP.trans a) (b.trans_le QR) (low.trans c) d e (f.trans top) g
  come := fun a b c d e f g => W.come (LP.trans a) (b.trans_le QR) (low.trans c) d (e.trans top) f g

/-- If the rest of the band is linked, ties in the part give a reach in the band. -/
theorem Ties.reach (T : Ties P Q s E M J)
    (outL : ∀ z, s ≤ z → z ≤ E → ∀ m, L ≤ m → m < P → J m z)
    (outR : ∀ z, s ≤ z → z ≤ E → ∀ m, Q < m → m ≤ R → J m z) :
    ∀ z, s ≤ z → z ≤ E → ∀ x, L ≤ x → x < R → M x z → right J R x z ∨ left J L x z := by
  intro z a b x Lx xR m
  rcases lt_or_ge x P with g|g
  · exact .inr fun m c d => outL z a b m c (by omega)
  rcases lt_or_ge x Q with g'|g'
  · refine (T g g' a le_rfl b (fun u p q => by obtain rfl := le_antisymm q p; exact m)).imp
      (fun k m c d => ?_) (fun k m c d => ?_)
    · rcases le_or_gt m Q with i|i
      · exact k z le_rfl le_rfl m c i
      exact outR z a b m i d
    rcases lt_or_ge m P with i|i
    · exact outL z a b m c i
    exact k z le_rfl le_rfl m i d
  exact .inl fun m c d => outR z a b m (by omega) d

/-- Births. The donor stands from before the birth until 30 dwells after it. -/
structure Kids (L R : ℤ) (h s E : ℝ) (M J : ℤ → ℝ → Prop) : Prop where
  born : ∀ {n o z}, L ≤ n → n < R → s ≤ o → o ≤ z → z ≤ E → ¬M n o → M n z →
    ∃ b, o < b ∧ b ≤ z ∧ (∀ u, b ≤ u → u ≤ z → M n u) ∧ (∀ u < b, ∃ y, u ≤ y ∧ y < b ∧ ¬M n y) ∧
      ((J n b ∧ (L < n → ∃ u < b, ∀ v, u ≤ v → v ≤ b+30*h → v ≤ E → M (n-1) v)) ∨
        (J (n+1) b ∧ (n+1 < R → ∃ u < b, ∀ v, u ≤ v → v ≤ b+30*h → v ≤ E → M (n+1) v)))

theorem Kids.flip (K : Kids L R h s E M J) : Kids (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) := by
  constructor
  intro n o z Ln nR so oz zE no m
  obtain ⟨b,ob,bz,run,new,side⟩ := K.born (n:=-n) (by omega) (by omega) so oz zE no m
  refine ⟨b,ob,bz,run,new,side.symm.imp (fun k => ⟨?_,fun lt => ?_⟩) (fun k => ⟨?_,fun lt => ?_⟩)⟩
  · rw [show 1-n = -n+1 by ring]; exact k.1
  · rw [show -(n-1) = -n+1 by ring]; exact k.2 (by omega)
  · rw [show 1-(n+1) = -n by ring]; exact k.1
  rw [show -(n+1) = -n-1 by ring]; exact k.2 (by omega)

/-- A member does not pass from the left end to the right end. -/
theorem World.no_swap (W : World L R h z₀ z₁ M J D Ev) (K : Kids L R h s E M J) (low : z₀ ≤ s) (top : E ≤ z₁)
    (good : ∀ z, s ≤ z → z ≤ E → ∀ x, L ≤ x → x < R → M x z → right J R x z ∨ left J L x z)
    (fix : ∀ {y t w}, L ≤ y → y < R → D y t w → s ≤ t → t ≤ E → Fixed J L R 10 h y t)
    {n : ℤ} {a b : ℝ} (Ln : L ≤ n) (nR : n < R) (sa : s+2*h ≤ a) (ab : a ≤ b) (bE : b ≤ E)
    (stay : ∀ u, a ≤ u → u ≤ b → M n u) (na : ¬right J R n a) (nb : ¬left J L n b) : False := by
  have pos := W.pos
  have la : left J L n a := (good a (by linarith) (by linarith) n Ln nR (stay a le_rfl ab)).resolve_left na
  -- the first loss on the left of n between a and b
  let S := Ev.filter fun w => ∃ y t, L ≤ y ∧ y < n ∧ D y t w ∧ a < w ∧ w ≤ b
  have loses {m : ℤ} {u v : ℝ} (Lm : L ≤ m) (mn : m ≤ n) (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b) (on : J m u)
      (off : ¬J m v) : ∃ y t w, L ≤ y ∧ y < n ∧ D y t w ∧ u < w ∧ w ≤ v := by
    obtain ⟨y,t,w,hy,Ly,yR,d,p,q⟩ := W.cut Lm (by omega) (by linarith) uv (by linarith) on off
    refine ⟨y,t,w,Ly,lt_of_le_of_ne (by omega) ?_,d,p,q⟩
    rintro rfl
    exact (W.short d).2.2.2 (stay w (by linarith) (by linarith))
  have some' : S.Nonempty := by
    unfold left at nb
    push Not at nb
    obtain ⟨m,Lm,mn,off⟩ := nb
    obtain ⟨y,t,w,Ly,yn,d,p,q⟩ := loses Lm mn le_rfl ab le_rfl (la m Lm mn) off
    exact ⟨w,Finset.mem_filter.mpr ⟨(W.short d).2.2.1,y,t,Ly,yn,d,p,q⟩⟩
  obtain ⟨w,hw,least⟩ := Finset.exists_min_image S id some'
  simp only [id] at least
  obtain ⟨-,y,t,Ly,yn,d,aw,wb⟩ := Finset.mem_filter.mp hw
  obtain ⟨tw,wt,-,dead⟩ := W.short d
  have first {m : ℤ} {v : ℝ} (Lm : L ≤ m) (mn : m ≤ n) (av : a ≤ v) (vw : v < w) : J m v := by
    by_contra off
    obtain ⟨y',t',w',Ly',yn',d',p,q⟩ := loses Lm mn le_rfl av (by linarith) (la m Lm mn) off
    have := least w' (Finset.mem_filter.mpr ⟨(W.short d').2.2.1,y',t',Ly',yn',d',p,by linarith⟩)
    linarith
  have fixed := fix Ly (by omega) d (by linarith) (by linarith)
  have rw : right J R n w := (good w (by linarith) (by linarith) n Ln nR (stay w aw.le wb)).resolve_right fun g =>
    dead (by have := (W.ends (g (y+1) (by omega) (by omega))).1; rwa [add_sub_cancel_right] at this)
  have there {x : ℤ} (nx : n ≤ x) (xR : x < R) : M x w := by
    rcases eq_or_lt_of_le nx with rfl|lt
    · exact stay w aw.le wb
    exact (W.ends (rw x lt xR.le)).2
  -- a loss on the right side shortly before w cannot be made good by w
  have hurt {x : ℤ} {t' w' : ℝ} (nx : n ≤ x) (xR : x < R) (d' : D x t' w') (tw' : t < w') (wa : w' ≤ a) : False := by
    obtain ⟨p,q,-,gone⟩ := W.short d'
    have := W.back (by omega) xR (show z₀ ≤ t' by linarith) p.le (show w' ≤ w by linarith) (by linarith)
      (W.held d' t' (by linarith) le_rfl) gone (there nx xR)
    linarith
  rcases le_or_gt a t with at'|ta
  · rcases fixed with g|g
    · by_cases near₀ : a ≤ t-2*h
      · obtain ⟨o,p,q,no⟩ := W.wide d (t-2*h) (by linarith) (by linarith)
        exact no ⟨first Ly yn.le (by linarith) (by linarith),g o (by linarith) (by linarith) (y+1) (by omega) (by omega)⟩
      push Not at near₀
      exact na fun m c e => g a (by linarith) at' m (by omega) e
    exact W.last d ⟨g t (by linarith) le_rfl y Ly le_rfl,first (by omega) (by omega) at' tw⟩
  -- the last call of the lost pitch lies less than a dwell before a
  have fromRight (g : right J R n t) : False := by
    unfold right at na
    push Not at na
    obtain ⟨m,nm,mR,off⟩ := na
    obtain ⟨x,t',w',hx,-,xR,d',p,q⟩ := W.cut (by omega) mR (by linarith) ta.le (by linarith) (g m nm mR) off
    exact hurt (by omega) xR d' p q
  have open' (g : left J L y t) : ¬J (y+1) t := fun k => W.last d ⟨g y Ly le_rfl,k⟩
  by_cases was : M n t
  · refine fromRight ?_
    rcases fixed with g|g
    · exact fun m c e => g t (by linarith) le_rfl m (by omega) e
    refine (good t (by linarith) (by linarith) n Ln nR was).resolve_right fun k => ?_
    exact open' (g t (by linarith) le_rfl) (k (y+1) (by omega) (by omega))
  have lft : left J L y t := by
    refine (fixed.resolve_left fun g => was ?_) t (by linarith) le_rfl
    exact (W.ends (g t (by linarith) le_rfl n yn nR.le)).2
  obtain ⟨β,tβ,βa,run,new,side⟩ := K.born Ln nR (by linarith) ta.le (by linarith) was (stay a le_rfl ab)
  rcases side with ⟨-,peer⟩|⟨tie,peer⟩
  swap
  · -- born from the right: the donor was tied to the right end before the birth
    unfold right at na
    push Not at na
    obtain ⟨m,nm,mR,off⟩ := na
    rcases eq_or_lt_of_le (show n+1 ≤ m by omega) with rfl|lt
    · obtain ⟨x,t',w',hx,-,xR,d',p,q⟩ := W.cut (by omega) mR (by linarith) βa (by linarith) tie off
      exact hurt (by omega) xR d' (by linarith) q
    obtain ⟨u,uβ,all⟩ := peer (by omega)
    obtain ⟨o,p,q,no⟩ := new (max u t) (max_lt uβ tβ)
    have p₁ := (le_max_left u t).trans p
    have p₂ := (le_max_right u t).trans p
    have g := (good o (by linarith) (by linarith) (n+1) (by omega) (by omega) (all o p₁ (by linarith) (by linarith))).resolve_right
      fun k => no (by have := (W.ends (k (n+1) (by omega) le_rfl)).1; rwa [add_sub_cancel_right] at this)
    obtain ⟨x,t',w',hx,-,xR,d',p',q'⟩ := W.cut (by omega) mR (by linarith) (by linarith) (by linarith) (g m lt mR) off
    exact hurt (by omega) xR d' (by linarith) q'
  -- born from the left: so was every pitch down to the lost one, all after t
  have chain (i : ℕ) : ∀ x : ℤ, x = n-i → y+1 ≤ x → ∃ β, t < β ∧ β ≤ a ∧
      (∃ u < β, ∀ v, u ≤ v → v ≤ β+30*h → v ≤ E → M (x-1) v) ∧ ∀ u < β, ∃ o, u ≤ o ∧ o < β ∧ ¬M x o := by
    induction i with
    | zero =>
      intro x hx yx
      obtain rfl : x = n := by simpa using hx
      exact ⟨β,tβ,βa,peer (by omega),new⟩
    | succ i ih =>
      intro x hx yx
      push_cast at hx
      obtain ⟨β,tβ,βa,⟨u,uβ,all⟩,new⟩ := ih (x+1) (by omega) (by omega)
      rw [add_sub_cancel_right] at all
      obtain ⟨o,p,q,no⟩ := new (max u t) (max_lt uβ tβ)
      have p₁ := (le_max_left u t).trans p
      have p₂ := (le_max_right u t).trans p
      have here := all o p₁ (by linarith) (by linarith)
      have empty : ¬M x t := by
        intro k
        rcases good t (by linarith) (by linarith) x (by omega) (by omega) k with g|g
        · exact was (W.ends (g n (by omega) nR.le)).2
        exact open' lft (g (y+1) (by omega) yx)
      obtain ⟨β',p',q',-,new',side⟩ := K.born (n:=x) (by omega) (by omega) (by linarith) p₂ (by linarith) empty here
      rcases side with ⟨-,c⟩|⟨-,c⟩
      · exact ⟨β',p',by linarith,c (by omega),new'⟩
      obtain ⟨u',uβ',all'⟩ := c (by omega)
      exact (no (all' o (by linarith) (by linarith) (by linarith))).elim
  obtain ⟨β,p,q,⟨u,uβ,all⟩,-⟩ := chain (n-(y+1)).toNat (y+1) (by omega) le_rfl
  have := all w (by linarith) (by linarith) (by linarith)
  rw [add_sub_cancel_right] at this
  exact dead this

/-- Every stay is tied through to one end, once every member reaches an end at every date. -/
theorem World.ties (W : World L R h z₀ z₁ M J D Ev) (K : Kids L R h s E M J) (low : z₀ ≤ s) (top : E ≤ z₁)
    (good : ∀ z, s ≤ z → z ≤ E → ∀ x, L ≤ x → x < R → M x z → right J R x z ∨ left J L x z)
    (fix : ∀ {y t w}, L ≤ y → y < R → D y t w → s ≤ t → t ≤ E → Fixed J L R 10 h y t) :
    Ties L R (s+2*h) E M J := by
  intro n y z Ln nR sy yz zE stay
  by_contra no
  push Not at no
  obtain ⟨⟨a,ya,az,na⟩,b,yb,bz,nb⟩ := no
  rcases le_total a b with ab|ba
  · exact W.no_swap K low top good fix Ln nR (by linarith) ab (by linarith)
      (fun u p q => stay u (by linarith) (by linarith)) na nb
  refine W.flip.no_swap K.flip low top (fun z a b x p q m => ?_) (fun {x t w} p q d a b => ?_) (n:=-n) (by omega)
    (by omega) (by linarith) ba (by linarith) (fun u p q => by simpa using stay u (by linarith) (by linarith))
    (fun g => nb (flip_right.mp g)) (fun g => na (flip_left.mp g))
  · refine (good z a b (-x) (by omega) (by omega) m).symm.imp (fun g => ?_) (fun g => ?_)
    · simpa using flip_right.mpr g
    simpa using flip_left.mpr g
  refine (fix (y:=-x) (by omega) (by omega) d a b).symm.imp (fun g z p q => ?_) (fun g z p q => ?_)
  · simpa using flip_right.mpr (g z p q)
  simpa using flip_left.mpr (g z p q)

/-- The ties of a band of any width. In a part of at most 21 pitches nothing stands apart for long; the rest of the
band stands and is linked in that first stretch. -/
theorem ties_of_part {s₁ E₁ : ℝ} (W : World L R h z₀ z₁ M J D Ev) (LP : L ≤ P) (QR : Q ≤ R) (thin : Q ≤ P+21)
    (G : Settled P Q h s₁ E₁ M J (fun y t w => D y t w ∧ w ≤ E₁)) (K : Kids L R h s₁ E M J) (low : z₀ ≤ s₁) (long : s₁+25265*h ≤ E₁)
    (E₁E : E₁ ≤ E) (top : E ≤ z₁)
    (outL : L < P → ∀ z, s₁ ≤ z → z ≤ E₁ → M (P-1) z) (outR : Q < R → ∀ z, s₁ ≤ z → z ≤ E₁ → M Q z)
    (linkL : ∀ z, s₁ ≤ z → z ≤ E₁ → ∀ m, L ≤ m → m < P → J m z)
    (linkR : ∀ z, s₁ ≤ z → z ≤ E₁ → ∀ m, Q < m → m ≤ R → J m z) : Ties L R (s₁+25217*h) E M J := by
  have pos := W.pos
  have V := W.part LP QR low (E₁E.trans top) outL outR
  have T₀ : Ties P Q (s₁+25200*h) E₁ M J := G.ties V thin le_rfl le_rfl
  have near₀ := T₀.reach (L:=L) (R:=R) (fun z a b => linkL z (by linarith) b)
    (fun z a b => linkR z (by linarith) b)
  have U : World L R h (s₁+25200*h) z₁ M J D Ev := W.later (by linarith)
  have all := (U.later (s:=s₁+25200*h+15*h) (by linarith)).whole (fun z a b => near₀ z (by linarith) (by linarith))
    (fun {y t w} a b d p q => by
      obtain ⟨tw,wt,-,-⟩ := W.short d
      exact U.steady a b d (by linarith) (by linarith) (fun z p' q' => near₀ z (by linarith) (by linarith) y a b
        (W.held d z (by linarith) q')))
  have K' : Kids L R h (s₁+25215*h) E M J := by
    constructor
    intro n o z a b c d e f g
    exact K.born a b (by linarith) d e f g
  rw [show s₁+25217*h = s₁+25215*h+2*h by ring]
  intro n y z Ln nR sy yz zE stay
  refine W.ties (s:=s₁+25215*h) (E:=E) K' (by linarith) top
    (fun z a b => (all z (by linarith) (b.trans top)).1)
    (fun {y t w} a b d p q => (all t (by linarith) (q.trans top)).2 y w a b d (by have := (W.short d).1; linarith)) Ln nR sy yz zE stay
end
end Gacs.Paper.Frontier.Front
