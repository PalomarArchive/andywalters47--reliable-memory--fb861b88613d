module

public import Gacs.Paper.S11.Medium

/-! §21.1, for Lemma 21.8. A patch of small cells in a wrong color can only sit between two upper bodies.
Each work period sweeps every gap which is shorter than a body. The patch outlives a sweep only when the upper body
next to it is lost close to that date. A lost body was removed from behind, by a displaced neighbour. Within 28
periods the hole beside that neighbour is touched again, by a newborn, and a newborn stays for a long time. So on
each side of the patch only one body can be lost, and the third sweep succeeds. Only facts on the upper bodies in
one interval are used here. A dormant body is not seen by its neighbours, so a remover can itself be a recent
arrival. Nothing is assumed on the place where it came from. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cordon
open scoped NNReal

/-- Linear arithmetic on dates. -/
macro "dates" : tactic =>
  `(tactic| (simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_zero,NNReal.coe_one] at *; linarith))

/-- The upper bodies near `c` in one interval of time. -/
structure Yard (W : ℤ) (H l T E : ℝ≥0) (c R : ℤ) (on : ℤ → ℝ≥0 → Prop) : Prop where
  pos : 0 < W
  apart : ∀ y z t, on y t → on z t → y ≠ z → W ≤ |y-z|
  /-- Every tile is touched in each window of 28 periods. -/
  touch : ∀ k s, |k-c| ≤ R → T+28*H ≤ s → s ≤ E → ∃ z r, |z-k| < W ∧ r ≤ s ∧ s < r+28*H ∧ on z r
  /-- A newborn body stays for 150 periods. -/
  stay : ∀ z s u t, |z-c| ≤ R → T ≤ s → s ≤ u → u ≤ t → t ≤ s+150*H → t ≤ E → ¬on z s → on z u → on z t
  tail : l ≤ H
  /-- A lost body was removed by a displaced neighbour, which is there from 5 periods before to 80 periods after. The
  lost body itself is there for the time `l` after the decision. -/
  drop : ∀ z u t, |z-c| ≤ R → T+H ≤ u → u ≤ t → t ≤ E → on z u → ¬on z t →
    ∃ e g x, W < |e-z| ∧ |e-z| < 2*W ∧ u ≤ x ∧ x ≤ t ∧ g ≤ x ∧ x ≤ g+H ∧ (∀ r ∈ Set.Icc g (g+l), on z r) ∧ ¬on z x ∧
      ∀ r, T ≤ r → g ≤ r+5*H → r ≤ g+80*H → r ≤ E → on e r

/-- The place of the patch from date `S` on, seen from the upper bodies. A sample may lag by `m`. -/
structure Patch (W : ℤ) (m H l S E : ℝ≥0) (c R : ℤ) (on : ℤ → ℝ≥0 → Prop) (Y : ℝ≥0 → ℤ) : Prop where
  lag : m ≤ H
  near : ∀ t ∈ Set.Icc (S+m) E, |Y t-c| + 8*W ≤ R
  /-- It is not inside a body, and does not pass one. -/
  out : ∀ z a b s, S ≤ a → b ≤ E → (∀ r ∈ Set.Icc a (b+l), on z r) → s ∈ Set.Icc (a+m) b → Y s < z ∨ z+W ≤ Y s
  cross : ∀ z a b s t, S ≤ a → b ≤ E → (∀ r ∈ Set.Icc a (b+l), on z r) → s ∈ Set.Icc (a+m) b → t ∈ Set.Icc (a+m) b →
    (z < Y s ↔ z < Y t)
  /-- The arms of one period cover every short gap. -/
  sweep : ∀ e r s, e < r → r-e < 2*W → S ≤ s → s+3*H ≤ E → (∀ q ∈ Set.Icc s (s+3*H+l), on e q) →
    (∀ q ∈ Set.Icc s (s+3*H+l), on r q) → ¬(e < Y (s+H) ∧ Y (s+H) < r)

/-- `u` lies strictly between `v` and `y`. -/
def between (v u y : ℤ) := (v < u ∧ u < y) ∨ (y < u ∧ u < v)

variable {W c R : ℤ} {m H l T S E F : ℝ≥0} {on : ℤ → ℝ≥0 → Prop} {Y : ℝ≥0 → ℤ}

/-- A body lost soon after a date was there at that date. -/
theorem Yard.old (h : Yard W H l T E c R on) {z : ℤ} {u t s : ℝ≥0} (loc : |z-c| ≤ R) (ut : u ≤ t) (te : t ≤ E)
    (o : on z u) (no : ¬on z t) (ts : T ≤ s) (su : s ≤ u) (soon : t ≤ s+150*H) : on z s :=
  by_contra fun q => no (h.stay z s u t loc ts su ut soon te q o)

/-- A body near every place at every date. -/
theorem Yard.now (h : Yard W H l T E c R on) (TS : T+29*H ≤ S) (SE : S ≤ E) {k : ℤ} (loc : |k-c| + 3*W ≤ R) :
    ∃ z, |z-k| < 3*W ∧ on z S := by
  have W₀ := h.pos
  have hH : (0:ℝ) ≤ H := H.2
  obtain ⟨z,r,near,rs,sr,o⟩ := h.touch k S (by omega) (by dates) SE
  by_cases q : on z S
  · exact ⟨z,by omega,q⟩
  obtain ⟨e,g,x,_,l',uv,vt,gv,vg,_,_,on'⟩ := h.drop z r S (by have := abs_sub_le z k c; omega) (by dates) rs SE o q
  exact ⟨e,by have := abs_sub_le e z k; omega,on' S (by dates) (by dates) (by dates) SE⟩

/-- Near every place some body stays for the next 5 periods. -/
theorem Yard.wall (h : Yard W H l T E c R on) (TS : T+29*H ≤ S) (SE : S ≤ E) {k : ℤ} (loc : |k-c| + 3*W ≤ R) :
    ∃ e, |e-k| < 5*W ∧ ∀ r, S ≤ r → r ≤ S+5*H → r ≤ E → on e r := by
  have W₀ := h.pos
  have hH : (0:ℝ) ≤ H := H.2
  obtain ⟨z,near,o⟩ := h.now TS SE loc
  by_cases q : ∀ r, S ≤ r → r ≤ S+5*H → r ≤ E → on z r
  · exact ⟨z,by omega,q⟩
  push Not at q
  obtain ⟨t,a,b,b',no⟩ := q
  obtain ⟨e,g,x,_,l',ux,xt,gx,xg,_,_,on'⟩ := h.drop z S t (by have := abs_sub_le z k c; omega) (by dates) a b' o no
  exact ⟨e,by have := abs_sub_le e z k; omega,fun r r₁ r₂ r₃ => on' r (by dates) (by dates) (by dates) r₃⟩

/-- Next to the patch some body is lost around every date. -/
theorem Patch.loss (h : Yard W H l T F c R on) (p : Patch W m H l S E c R on Y) (EF : E+H ≤ F) (TS : T ≤ S) {s : ℝ≥0}
    (lo : S+28*H ≤ s) (hi : s+3*H ≤ E) :
    ∃ v r t, |v-c| + 5*W ≤ R ∧ s < r+28*H ∧ r ≤ t ∧ t ≤ s+4*H ∧ on v r ∧ ¬on v t ∧
      ∀ e, W ≤ |e-v| → on e s → ¬between v e (Y (s+H)) := by
  have W₀ := h.pos
  have Ss : S ≤ s := le_self_add.trans lo
  have hl := h.tail
  have sE : s ≤ E := le_self_add.trans hi
  have sF : s ≤ F := (sE.trans le_self_add).trans EF
  have s3 : s+3*H+l ≤ s+4*H := by dates
  have s0 : s ≤ s+3*H+l := by rw [add_assoc]; exact le_self_add
  have h1 : s+H ≤ s+3*H := add_le_add_right (le_mul_of_one_le_left (zero_le (a:=H)) (by norm_num)) s
  have mid : s+H ∈ Set.Icc (s+m) (s+3*H) := ⟨add_le_add_right p.lag s,h1⟩
  have n := p.near (s+H) ⟨add_le_add Ss p.lag,h1.trans hi⟩
  rw [← le_sub_iff_add_le,abs_le] at n
  have Ts : T+28*H ≤ s := (add_le_add_left TS _).trans lo
  obtain ⟨z₁,r₁,d₁,b₁,a₁,o₁⟩ := h.touch (Y (s+H)) s (by rw [abs_le]; omega) Ts sF
  rw [abs_lt] at d₁
  by_cases q₁ : ∀ q ∈ Set.Icc r₁ (s+3*H+l), on z₁ q
  swap
  · push Not at q₁
    obtain ⟨t,⟨tl,tu⟩,no⟩ := q₁
    refine ⟨z₁,r₁,t,by rw [← le_sub_iff_add_le,abs_le]; omega,a₁,tl,tu.trans s3,o₁,no,fun e k _ => ?_⟩
    rw [le_abs] at k
    unfold between
    omega
  have f₁ : ∀ q ∈ Set.Icc s (s+3*H+l), on z₁ q := fun q k => q₁ q ⟨b₁.trans k.1,k.2⟩
  have g₁ := p.out z₁ s (s+3*H) (s+H) Ss hi f₁ mid
  obtain ⟨z₂,r₂,d₂,b₂,a₂,o₂⟩ := h.touch (z₁-W) s (by rw [abs_le]; omega) Ts sF
  rw [abs_lt] at d₂
  by_cases q₂ : ∀ q ∈ Set.Icc r₂ (s+3*H+l), on z₂ q
  swap
  · push Not at q₂
    obtain ⟨t,⟨tl,tu⟩,no⟩ := q₂
    refine ⟨z₂,r₂,t,by rw [← le_sub_iff_add_le,abs_le]; omega,a₂,tl,tu.trans s3,o₂,no,fun e k he => ?_⟩
    unfold between
    by_cases same : e = z₁
    · omega
    have l := h.apart e z₁ s he (f₁ s ⟨le_rfl,s0⟩) same
    rw [le_abs] at k l
    omega
  have f₂ : ∀ q ∈ Set.Icc s (s+3*H+l), on z₂ q := fun q k => q₂ q ⟨b₂.trans k.1,k.2⟩
  have g₂ := p.out z₂ s (s+3*H) (s+H) Ss hi f₂ mid
  have k := h.apart z₁ z₂ s (f₁ s ⟨le_rfl,s0⟩) (f₂ s ⟨le_rfl,s0⟩) (by omega)
  rw [le_abs] at k
  exact absurd ⟨by omega,by omega⟩ (p.sweep z₂ z₁ s (by omega) (by omega) Ss hi f₂ f₁)

/-- Two bodies less than two bodies apart, both there for three periods: the patch is not between them. -/
theorem Patch.beside (h : Yard W H l T F c R on) (p : Patch W m H l S E c R on Y) (_EF : E+H ≤ F) {e v : ℤ} {s : ℝ≥0}
    (lo : S ≤ s) (hi : s+3*H ≤ E) (ne : e ≠ v) (near : |e-v| < 2*W) (oe : ∀ q ∈ Set.Icc s (s+3*H+l), on e q)
    (ov : ∀ q ∈ Set.Icc s (s+3*H+l), on v q) {t : ℝ≥0} (ht : t ∈ Set.Icc (s+m) (s+3*H)) : e < Y t ↔ v < Y t := by
  have W₀ := h.pos
  have h1 : s+H ≤ s+3*H := add_le_add_right (le_mul_of_one_le_left (zero_le (a:=H)) (by norm_num)) s
  have mid : s+H ∈ Set.Icc (s+m) (s+3*H) := ⟨add_le_add_right p.lag s,h1⟩
  rw [p.cross e s _ t _ lo hi oe ht mid,p.cross v s _ t _ lo hi ov ht mid]
  have a := p.out e s _ _ lo hi oe mid
  have b := p.out v s _ _ lo hi ov mid
  rw [abs_lt] at near
  rcases lt_or_gt_of_ne ne with l | l
  · have := p.sweep e v s l (by omega) lo hi oe ov
    omega
  · have := p.sweep v e s l (by omega) lo hi ov oe
    omega

/-- A loss beside the patch, with its remover behind the lost body, and the newborn which comes to the hole. -/
structure Event (W : ℤ) (H l S F : ℝ≥0) (on : ℤ → ℝ≥0 → Prop) (Y : ℝ≥0 → ℤ) (s : ℝ≥0) (e v w : ℤ) (g x r : ℝ≥0) : Prop where
  low : s < g+29*H
  gx : g ≤ x
  xg : x ≤ g+H
  high : x ≤ s+4*H
  old : ∀ q ∈ Set.Icc S (g+l), on v q
  gone : ¬on v x
  off : W < |e-v|
  near : |e-v| < 2*W
  keeps : ∀ q, g ≤ q+5*H → q ≤ g+80*H → S ≤ q → q ≤ F → on e q
  next : ∀ u, W ≤ |u-v| → on u s → ¬between v u (Y (s+H))
  behind : between e v (Y g)
  xr : x ≤ r
  rx : r ≤ x+28*H
  born : ∃ b, g ≤ b ∧ b ≤ x ∧ ¬on w b
  lives : ∀ q, r ≤ q → q ≤ g+150*H → q ≤ F → on w q
  far : W ≤ |w-e|
  close : |w-e| < 2*W
  front : between e w (Y (r+H))
  turn : e < v ↔ e < w

theorem Patch.event (h : Yard W H l T F c R on) (p : Patch W m H l S E c R on Y) (EF : E+H ≤ F) (TS : T+H ≤ S) {s : ℝ≥0}
    (lo : S+33*H ≤ s) (hi : s+35*H ≤ E) (soon : s+4*H ≤ S+150*H) :
    ∃ e v w g x r, Event W H l S F on Y s e v w g x r := by
  have W₀ := h.pos
  have hH : (0:ℝ) ≤ H := H.2
  have hm := p.lag
  have hl := h.tail
  have l₀ : (0:ℝ) ≤ l := l.2
  obtain ⟨v,r,t,loc,a,rt,ts,o,no,next⟩ := p.loss h EF (by dates) (s:=s) (by dates) (by dates)
  obtain ⟨e,g,x,off,near,rx,xt,gx,xg,wait,nx,keep⟩ := h.drop v r t (by omega) (by dates) rt (by dates) o no
  have og := wait g ⟨le_rfl,le_self_add⟩
  have old : ∀ q ∈ Set.Icc S (g+l), on v q := fun q hq => by
    obtain ⟨q₁,q₂⟩ := hq
    rcases le_total g q with c | c
    · exact wait q ⟨c,q₂⟩
    clear q₂
    exact h.old (by omega) gx (by dates) og nx (by dates) c (by dates)
  have keeps : ∀ q, g ≤ q+5*H → q ≤ g+80*H → S ≤ q → q ≤ F → on e q := fun q q₁ q₂ q₃ q₄ =>
    keep q (by dates) q₁ q₂ q₄
  have ne : e ≠ v := by
    intro q
    rw [q,sub_self,abs_zero] at off
    omega
  -- the patch is beyond the lost body
  have behind : between e v (Y g) := by
    obtain ⟨b,hb⟩ : ∃ b, b+3*H = g := by
      obtain ⟨b,hb⟩ := exists_add_of_le (show 3*H ≤ g by have : (0:ℝ) ≤ S := S.2; dates)
      exact ⟨b,by rw [hb,add_comm]⟩
    have hb' : (b:ℝ)+3*H = g := by exact_mod_cast hb
    have side := p.beside h EF (s:=b) (t:=g) (by dates) (by dates) ne near
      (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact keeps q (by dates) (by dates) (by dates) (by dates))
      (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact old q ⟨by dates,by dates⟩) ⟨by dates,by dates⟩
    -- the remover is not between the lost body and the patch
    have es : on e s := keeps s (by dates) (by dates) (by dates) (by dates)
    have n := next e off.le es
    have eg : e < Y g ↔ e < Y (s+H) := by
      rcases le_total g s with q | q
      · exact p.cross e b (s+H) g (s+H) (by dates) (by dates)
          (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact keeps q (by dates) (by dates) (by dates) (by dates))
          ⟨by dates,by dates⟩ ⟨by dates,by dates⟩
      · obtain ⟨k,hk⟩ : ∃ k, k+H = s := by
          obtain ⟨k,hk⟩ := exists_add_of_le (show H ≤ s by have : (0:ℝ) ≤ S := S.2; dates)
          exact ⟨k,by rw [hk,add_comm]⟩
        have hk' : (k:ℝ)+H = s := by exact_mod_cast hk
        exact p.cross e k (s+4*H) g (s+H) (by dates) (by dates)
          (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact keeps q (by dates) (by dates) (by dates) (by dates))
          ⟨by dates,by dates⟩ ⟨by dates,by dates⟩
    have o₁ := p.out e b g g (by dates) (by dates)
      (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact keeps q (by dates) (by dates) (by dates) (by dates)) ⟨by dates,le_rfl⟩
    have o₂ := p.out v b g g (by dates) (by dates)
      (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact old q ⟨by dates,by dates⟩) ⟨by dates,le_rfl⟩
    have o₃ : Y (s+H) < e ∨ e+W ≤ Y (s+H) := by
      obtain ⟨k,hk⟩ : ∃ k, k+H = s := by
        obtain ⟨k,hk⟩ := exists_add_of_le (show H ≤ s by have : (0:ℝ) ≤ S := S.2; dates)
        exact ⟨k,by rw [hk,add_comm]⟩
      have hk' : (k:ℝ)+H = s := by exact_mod_cast hk
      exact p.out e k (s+H) (s+H) (by dates) (by dates)
        (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact keeps q (by dates) (by dates) (by dates) (by dates))
        ⟨by dates,le_rfl⟩
    unfold between at n ⊢
    omega
  -- the hole beside the remover is touched again
  let k := if e < v then e+W else e-W
  have kc : |k-c| + W ≤ R := by
    rw [abs_lt] at near
    rw [← le_sub_iff_add_le,abs_le] at loc ⊢
    dsimp only [k]
    split_ifs <;> omega
  obtain ⟨w,r',near',b₁,b₂,o'⟩ := h.touch k (x+28*H) (by omega) (by dates) (by dates)
  have er : on e r' := keeps r' (by dates) (by dates) (by dates) (by dates)
  have xr' : x ≤ r' := by dates
  have we : w ≠ e := by
    rintro rfl
    dsimp only [k] at near'
    split_ifs at near' <;> rw [abs_lt] at near' <;> omega
  have far := h.apart w e r' o' er we
  have born : ∃ b, g ≤ b ∧ b ≤ x ∧ ¬on w b := by
    by_cases wv : w = v
    · exact ⟨x,gx,le_rfl,wv ▸ nx⟩
    refine ⟨g,le_rfl,gx,fun q => ?_⟩
    have := h.apart w v g q og wv
    dsimp only [k] at near'
    rw [le_abs] at this far
    rw [lt_abs] at off
    split_ifs at near' <;> rw [abs_lt] at near' near <;> omega
  have lives : ∀ q, r' ≤ q → q ≤ g+150*H → q ≤ F → on w q := by
    intro q q₁ q₂ q₃
    obtain ⟨b,gb,bx,nb⟩ := born
    refine h.stay w b r' q ?_ (by dates) (by dates) q₁ (by dates) q₃ nb o'
    have := abs_sub_le w k c
    omega
  have close : |w-e| < 2*W := by
    dsimp only [k] at near'
    rw [le_abs] at far
    rw [abs_lt]
    split_ifs at near' <;> rw [abs_lt] at near' <;> omega
  suffices fin : between e w (Y (r'+H)) ∧ (e < v ↔ e < w) from
    ⟨e,v,w,g,x,r',by dates,gx,xg,by dates,old,nx,off,near,keeps,next,behind,xr',by dates,born,lives,far,close,fin.1,fin.2⟩
  have rE : r'+3*H ≤ E := by dates
  have Sr : S ≤ r' := by dates
  have side := p.beside h EF (t:=r'+H) Sr rE we.symm (by rwa [abs_sub_comm] at close)
    (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact keeps q (by dates) (by dates) (by dates) (by dates))
    (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact lives q (by dates) (by dates) (by dates)) ⟨by dates,by dates⟩
  obtain ⟨b,hb⟩ : ∃ b, b+3*H = g := by
    obtain ⟨b,hb⟩ := exists_add_of_le (show 3*H ≤ g by have : (0:ℝ) ≤ S := S.2; dates)
    exact ⟨b,by rw [hb,add_comm]⟩
  have hb' : (b:ℝ)+3*H = g := by exact_mod_cast hb
  have eg := p.cross e b (r'+H) g (r'+H) (by dates) (by dates)
    (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact keeps q (by dates) (by dates) (by dates) (by dates))
    ⟨by dates,by dates⟩ ⟨by dates,by dates⟩
  have o₁ := p.out e b (r'+H) (r'+H) (by dates) (by dates)
    (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact keeps q (by dates) (by dates) (by dates) (by dates)) ⟨by dates,le_rfl⟩
  have o₂ := p.out w r' (r'+H) (r'+H) Sr (by dates)
    (fun q hq => by obtain ⟨q₁,q₂⟩ := hq; exact lives q (by dates) (by dates) (by dates)) ⟨by dates,le_rfl⟩
  dsimp only [k] at near'
  rw [le_abs] at far
  unfold between at behind ⊢
  split_ifs at near' <;> rw [abs_lt] at near' <;> omega

/-- One side of the patch loses only one body. -/
theorem Patch.clash (h : Yard W H l T F c R on) (p : Patch W m H l S E c R on Y) (EF : E+H ≤ F) {s s' : ℝ≥0} {e v w e' v' w' : ℤ}
    {g x r g' x' r' : ℝ≥0} (a : Event W H l S F on Y s e v w g x r) (b : Event W H l S F on Y s' e' v' w' g' x' r')
    (gap : s+34*H ≤ s') (lo : S+33*H ≤ s) (hi : s'+5*H ≤ E) (soon : s'+4*H ≤ S+120*H) (same : e < v ↔ e' < v') : False := by
  have W₀ := h.pos
  have hH : (0:ℝ) ≤ H := H.2
  have hm := p.lag
  have hl := h.tail
  have l₀ : (0:ℝ) ≤ l := l.2
  obtain ⟨a₁,a₂,a₃,a₄,aold,agone,aoff,anear,akeeps,anext,abehind,a₅,a₆,aborn,alives,afar,aclose,afront,turn⟩ := a
  obtain ⟨b₁,b₂,b₃,b₄,bold,bgone,boff,bnear,bkeeps,bnext,bbehind,b₅,b₆,bborn,blives,bfar,bclose,bfront,turn'⟩ := b
  have xg' : x ≤ g' := by dates
  have ne : v' ≠ v := fun q => agone (q ▸ bold x ⟨by dates,xg'.trans le_self_add⟩)
  have vg := bold g ⟨by dates,by dates⟩
  have apart := h.apart v' v g vg (aold g ⟨by dates,le_self_add⟩) ne
  have vs := bold s ⟨by dates,by dates⟩
  have n₁ := anext v' apart vs
  -- the side of the later body, from the first event on
  have gE : g' ≤ E := by dates
  have c₁ := p.cross v' S g' g' g le_rfl gE bold ⟨by dates,le_rfl⟩ ⟨by dates,by dates⟩
  have c₂ := p.cross v' S g' g' (s+H) le_rfl gE bold ⟨by dates,le_rfl⟩ ⟨by dates,by dates⟩
  have o₁ := p.out v' S g' g le_rfl gE bold ⟨by dates,by dates⟩
  have o₂ := p.out v' S g' (s+H) le_rfl gE bold ⟨by dates,by dates⟩
  have o₃ := p.out v S g g le_rfl (by dates) aold ⟨by dates,le_rfl⟩
  -- the newborn beside the first remover
  have ws := alives s' (by dates) (by dates) (by dates)
  have wv : w ≠ v' := by
    obtain ⟨b,gb,bx,nb⟩ := aborn
    exact fun q => nb (q ▸ bold b ⟨by dates,(bx.trans xg').trans le_self_add⟩)
  have live : ∀ q ∈ Set.Icc r (s'+H+l), on w q := fun q hq => by
    obtain ⟨q₁,q₂⟩ := hq
    exact alives q q₁ (by dates) (by dates)
  have gF : g' ≤ F := by dates
  have d₁ := p.cross w r (s'+H) (r+H) (s'+H) (by dates) (by dates) live ⟨by dates,by dates⟩ ⟨by dates,le_rfl⟩
  have d₂ := p.out w r (s'+H) (s'+H) (by dates) (by dates) live ⟨by dates,le_rfl⟩
  have far : W ≤ |w-v'| := by
    by_cases late : x' ≤ g+80*H
    · -- the first remover is still there when the second body is lost
      have ev : e ≠ v' := fun q => bgone (q ▸ akeeps x' (by dates) late (by dates) (by dates))
      have k := h.apart e v' g (akeeps g (by dates) (by dates) (by dates) (by dates)) vg ev
      clear * - W₀ turn n₁ c₁ c₂ o₁ o₂ o₃ apart k abehind bbehind same aoff anear afar aclose afront boff
      unfold between at *
      rw [le_abs] at *
      rw [abs_lt] at anear aclose
      rw [lt_abs] at aoff boff
      omega
    · exact h.apart w v' g' (alives g' (by dates) (by dates) gF) (bold g' ⟨by dates,le_self_add⟩) wv
  have n₂ := bnext w far ws
  have c₃ := bnear
  clear * - W₀ turn n₁ n₂ c₁ c₂ o₁ o₂ o₃ d₁ d₂ far apart abehind bbehind same aoff anear afar aclose afront boff bnear
  unfold between at *
  rw [le_abs] at far apart afar
  rw [abs_lt] at anear aclose bnear
  rw [lt_abs] at aoff boff
  omega

/-- **No patch in a wrong color lives through 136 upper periods.** -/
theorem Patch.gone (h : Yard W H l T F c R on) (p : Patch W m H l S E c R on Y) (EF : E+H ≤ F) (TS : T+H ≤ S)
    (long : S+136*H ≤ E) : False := by
  have hH : (0:ℝ) ≤ H := H.2
  obtain ⟨e₁,v₁,w₁,g₁,x₁,r₁,a₁⟩ := p.event h EF TS (s:=S+33*H) (by dates) (by dates) (by dates)
  obtain ⟨e₂,v₂,w₂,g₂,x₂,r₂,a₂⟩ := p.event h EF TS (s:=S+67*H) (by dates) (by dates) (by dates)
  obtain ⟨e₃,v₃,w₃,g₃,x₃,r₃,a₃⟩ := p.event h EF TS (s:=S+101*H) (by dates) (by dates) (by dates)
  by_cases q : e₁ < v₁ ↔ e₂ < v₂
  · exact p.clash h EF a₁ a₂ (by dates) (by dates) (by dates) (by dates) q
  by_cases q' : e₂ < v₂ ↔ e₃ < v₃
  · exact p.clash h EF a₂ a₃ (by dates) (by dates) (by dates) (by dates) q'
  exact p.clash h EF a₁ a₃ (by dates) (by dates) (by dates) (by dates) (by tauto)

end Gacs.Paper.Frontier.Cordon
