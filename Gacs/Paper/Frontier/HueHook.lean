module

public import Gacs.Paper.Frontier.HueRun

/-! §§14.6, 14.8, 14.16, 21.12. A loss of the front cell after another one: in the phase before it or right after it the front cell is, or was just
made by, an arm or a member which may still send. Otherwise the lost cell was a germ all the time beside cells of the other color, and it carried
a mark, against which no germ may take its place. -/

@[expose] public section

namespace Gacs.Paper.Frontier.HueFilm
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus Cradle.Splice Control FirstHue
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {p : Design} {δ : ℝ} {r : Stage p δ}

/-- The last loss before i. -/
theorem last_loss {B : ℤ} {n : ℕ} {F : Films B n} {c : ℕ → ℤ} {m : ℕ} (i : ℕ) (mi : m ≤ i) (some : 0 < losses F c m i) :
    ∃ s, m ≤ s ∧ s < i ∧ ¬F.good (s+1) (c s) ∧ (∀ l, s < l → l < i → F.good (l+1) (c l)) ∧
      ∀ l, s < l → l ≤ i → losses F c m l = losses F c m i := by
  induction i, mi using Nat.le_induction with
  | base => simp [losses] at some
  | succ i mi ih =>
    have e := losses_succ (F:=F) (c:=c) mi
    by_cases g : F.good (i+1) (c i)
    · simp only [g,ite_true,add_zero] at e
      obtain ⟨s,ms,si,ls,a,b⟩ := ih (by omega)
      refine ⟨s,ms,by omega,ls,fun l sl li => ?_,fun l sl li => ?_⟩
      · rcases (show l < i ∨ l = i by omega) with h|h
        · exact a l sl h
        exact h ▸ g
      rcases (show l ≤ i ∨ l = i+1 by omega) with h|h
      · rw [e]; exact b l sl h
      rw [h]
    exact ⟨i,mi,by omega,g,fun l a b => by omega,fun l a b => by rw [show l = i+1 by omega]⟩

variable {σ : ℤ} {J M : Bool} {lo hi lo' hi' : ℤ} {n : ℕ} {T : ℕ → Time} (R : Run r σ J M lo hi lo' hi' n T)
include R
variable {m k : ℕ} {a e : ℤ} {q c : ℕ → ℤ} (X : R.film.Front m k a e q c) (kn : k ≤ n) (la : lo'+r.M.B ≤ a) (eh : e+8*r.M.B ≤ hi')
include X

/-- An arm or a member which may still send, at the front cell of date l or beside a new one. -/
def Hooked (r : Stage p δ) (σ : ℤ) (M : Bool) (T : ℕ → Time) (c : ℕ → ℤ) (l : ℕ) : Prop :=
  ∃ x w, T 0 < w+r.M.P.upper ∧ w ≤ T l ∧ Kind.solid (r.data x w).kind ∧
    ((r.data x w).kind = .member ∨ (r.data x w).core.val.age.val ≤ Gap15.stopAt r.s) ∧ (r.data x w).core.val.color = M ∧
    (∀ q, w ≤ q → q ≤ T l → r.present x q) ∧ (σ*x = c l ∨ σ*x = c l+r.M.B)

/-- Between two losses the front cell only steps down. -/
theorem Run.falls {s i : ℕ} (ms : m ≤ s) (ik : i ≤ k) (keep : ∀ l, s < l → l < i → R.film.good (l+1) (c l)) :
    ∀ l l', s < l → l ≤ l' → l' ≤ i → c l' ≤ c l := by
  intro l l' sl ll
  induction l', ll using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ l' ll ih =>
    intro li
    have := ih (by omega)
    have w := R.width
    rcases R.steady X (show m ≤ l' by omega) (by omega) (keep l' (by omega) (by omega)) with h|⟨h,_⟩ <;> omega

include kn la eh

/-- The front cell z of the dates l to i stands, with only the other color on the inner side. -/
theorem Run.stands {l i : ℕ} (ml : m ≤ l) (li : l ≤ i) (ik : i < k) (same : ∀ l', l ≤ l' → l' ≤ i → c l' = c i) {w : Time}
    (lo₁ : T l ≤ w) (hi₁ : w < T (i+1)) : Tinted r M (σ*c i) w ∧ Facing r (σ*c i) (!J) w ∧
      ∃ l', l ≤ l' ∧ l' ≤ i ∧ T l' ≤ w ∧ w < T (l'+1) ∧ r.h (σ*c i) w = r.h (σ*c i) (T l') := by
  obtain ⟨l',a,b,h1,h2⟩ := reel_index (n:=n) l lo₁ (i+1) (by omega) hi₁ (by omega)
  have li' : l' ≤ i := Nat.le_of_lt_succ b
  have e := same l' a li'
  obtain ⟨u,v,_⟩ := R.range (i:=l') X la eh (by omega) (by omega)
  have st := R.still (x:=σ*c i) (c:=c l') (show l' < n by omega) u v (by rw [e]; simp [R.width.le]) h1 h2
  have P : Tinted r M (σ*c l') (T l') := (X.pair l' (ml.trans a) (by omega)).good
  rw [e] at P
  have now : Tinted r M (σ*c i) w := by
    unfold Tinted Stage.present at P ⊢
    rwa [st]
  refine ⟨now,fun y near on => ?_,l',a,Nat.le_of_lt_succ b,h1,h2,st⟩
  have := R.face (i:=l') X kn la eh (by omega) (by omega) h1 h2 (by rwa [e]) on
  rw [show (r.data (σ*c i) w).core.val.color = M from now.2]
  exact this.symm

/-- The front cell wakes up as an arm or a member of the phase, or it does not wake. -/
theorem Run.wakes {l i : ℕ} (ml : m ≤ l) (li : l ≤ i) (ik : i < k) (same : ∀ l', l ≤ l' → l' ≤ i → c l' = c i) {b w : Time}
    (bl : b ≤ T l) (on : ∀ q, b ≤ q → q ≤ T l → r.present (σ*c i) q) (soft : ∀ q, b ≤ q → q ≤ T l → ¬Kind.solid (r.data (σ*c i) q).kind)
    (hw : w < T (i+1)) :
    (∃ l', l ≤ l' ∧ l' ≤ i ∧ Hooked r σ M T c l') ∨ ∀ q, b ≤ q → q ≤ w → ¬Kind.solid (r.data (σ*c i) q).kind := by
  by_cases ex : ∃ l', l ≤ l' ∧ l' ≤ i ∧ Kind.solid (r.data (σ*c i) (T l')).kind
  · left
    obtain ⟨a,b',s⟩ := Nat.find_spec ex
    have least := fun l' (h : l' < Nat.find ex) => Nat.find_min ex h
    generalize Nat.find ex = l' at a b' s least
    have in' := kn
    have stand (q : Time) (h1 : T l ≤ q) (h2 : q ≤ T l') := R.stands X kn la eh ml li ik same h1 (h2.trans_lt (R.reel.strict (by omega) (by omega)))
    have ne : l ≠ l' := fun e => soft _ bl le_rfl (e ▸ s)
    have lt : T l < T l' := R.reel.strict (by omega) (by omega)
    obtain ⟨u,v,_⟩ := R.range X la eh (show m ≤ i by omega) ik
    have t0 : 0 < T 0 := (mul_pos (by norm_num) R.pos).trans_le R.late
    have late : 2*r.M.P.upper < T l' :=
      ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (R.late.trans (R.reel.mono (Nat.zero_le _) (by omega)))).trans_lt lt
    obtain ⟨_,cap⟩ := fresh_solid (r:=r) R.funds late
      (fun q hq => R.guard _ u v _ (by simp [R.width.le]) q (hq.trans (R.reel.mono (by omega) le_rfl))) (bl.trans_lt lt)
      (fun q h1 h2 => by
        rcases le_total q (T l) with h|h
        · exact on q h1 h
        exact (stand q h h2).1.1)
      (fun q h1 h2 => by
        rcases le_total q (T l) with h|h
        · exact soft q h1 h
        obtain ⟨_,_,l₁,h3,h4,h5,h6,h7⟩ := stand q h h2.le
        have : l₁ < l' := R.reel.order (by omega) (h5.trans_lt h2)
        rw [show r.data (σ*c i) q = r.data (σ*c i) (T l₁) from congrArg (fun s => (r.cell s).2) h7]
        exact fun k => least l₁ this ⟨h3,h4,k⟩) s
    refine ⟨l',a,b',σ*c i,T l',?_,le_rfl,s,cap,(stand _ lt.le le_rfl).1.2,fun q h1 h2 => ?_,.inl (by rw [flip R.pm,same l' a b'])⟩
    · exact (R.reel.mono (Nat.zero_le _) (by omega)).trans_lt (lt_add_of_pos_right _ R.pos)
    obtain rfl := le_antisymm h2 h1
    exact (stand _ lt.le le_rfl).1.1
  right
  intro q h1 h2
  rcases le_total q (T l) with h|h
  · exact soft q h1 h
  obtain ⟨_,_,l₁,h3,h4,_,_,h7⟩ := R.stands X kn la eh ml li ik same h (h2.trans_lt hw)
  rw [show r.data (σ*c i) q = r.data (σ*c i) (T l₁) from congrArg (fun s => (r.cell s).2) h7]
  exact fun k => ex ⟨l₁,h3,h4,k⟩

/-- **A loss after another one finds an arm or a member in its phase or right after it.** -/
theorem Run.hook {i : ℕ} (mi : m ≤ i) (ik : i < k) (lost : ¬R.film.good (i+1) (c i)) (old : 0 < losses R.film c m i) :
    ∃ l, m ≤ l ∧ l ≤ k ∧ (losses R.film c m l = losses R.film c m i ∨ losses R.film c m l = losses R.film c m i+1) ∧
      Hooked r σ M T c l := by
  have w0 := R.width
  have hin : i < n := by omega
  obtain ⟨v,x,F,wide,_,next⟩ := R.fall X kn la eh mi ik lost
  have t01 : T 0 < T (i+1) := R.reel.strict (Nat.succ_pos i) hin
  rcases F.cause with call|⟨_,_,plain⟩
  · refine ⟨i+1,by omega,ik,.inr (by rw [losses_succ mi]; simp [lost]),x,v,t01.trans F.lag,F.early.le,call.1,call.2.1,F.ink,F.stays,?_⟩
    rcases next with h|⟨h,_⟩
    · exact .inl h.symm
    exact .inr (by omega)
  obtain ⟨s,ms,si,lostS,keep,count⟩ := last_loss i mi old
  obtain ⟨vs,xs,S,wideS,_,nextS⟩ := R.fall X kn la eh ms (by omega) lostS
  have falls := R.falls X ms ik.le keep
  obtain ⟨g1,g2,_⟩ := R.range X la eh mi ik
  obtain ⟨k1,k2,_⟩ := R.range X la eh ms (by omega)
  have top : T (i+1) ≤ T n := R.reel.mono hin le_rfl
  -- the first date of the front cell
  have ex : ∃ l, s < l ∧ l ≤ i ∧ c l = c i := ⟨i,si,le_rfl,rfl⟩
  obtain ⟨sl,li,cl⟩ := Nat.find_spec ex
  have least := fun l' (h : l' < Nat.find ex) => Nat.find_min ex h
  generalize Nat.find ex = l at sl li cl least
  have same (l' : ℕ) (h1 : l ≤ l') (h2 : l' ≤ i) : c l' = c i :=
    le_antisymm (cl ▸ falls l l' sl h1 h2) (falls l' i (by omega) h2 le_rfl)
  have ml : m ≤ l := by omega
  have done : (∃ l', l ≤ l' ∧ l' ≤ i ∧ Hooked r σ M T c l') → ∃ l, m ≤ l ∧ l ≤ k ∧
      (losses R.film c m l = losses R.film c m i ∨ losses R.film c m l = losses R.film c m i+1) ∧ Hooked r σ M T c l :=
    fun ⟨l',a,b,h⟩ => ⟨l',by omega,by omega,.inl (count l' (by omega) b),h⟩
  have stand (w : Time) (h1 : T l ≤ w) (h2 : w < T (i+1)) := R.stands X kn la eh ml li ik same h1 h2
  have lt : T l < T (i+1) := R.reel.strict (by omega) hin
  have t0 : 0 < T 0 := (mul_pos (by norm_num) R.pos).trans_le R.late
  have late : 4*r.M.P.upper < T l := R.late.trans_lt (R.reel.strict (by omega) (by omega))
  have here {y : ℤ} {K : ℤ} (hy : |y-σ*c i| ≤ K*(r.M.B:ℤ)) (h : K*(r.M.B:ℤ) ≤ 8*(r.M.B:ℤ)) (q : Time) (hq : q ≤ v) :
      Fourteen.guard r.M r.h y q true := R.guard _ g1 g2 y (hy.trans h) q ((hq.trans F.early.le).trans top)
  have tame : ∀ {b : Time}, Tame r (σ*c i) M b v := fun z hz q _ hq =>
    R.tame _ g1 g2 z (by omega) q ((hq.trans F.early.le).trans top)
  -- a cell born at T l
  have newborn (absent : ¬r.present (σ*c i) (T (l-1))) (born : Ten.birth r.M.L r.h (σ*c i) (T l)) :
      ∃ l, m ≤ l ∧ l ≤ k ∧ (losses R.film c m l = losses R.film c m i ∨ losses R.film c m l = losses R.film c m i+1) ∧
        Hooked r σ M T c l := by
    have lv : T l ≤ v := by
      by_contra! no
      obtain ⟨s',⟨w,wl,flat⟩,vac⟩ := born.2
      have a : max v w < T l := max_lt no wl
      obtain ⟨f,f1,f2⟩ := exists_between a
      refine vac ?_
      rw [←flat f ((le_max_right _ _).trans_lt f1) f2,F.flat f ((le_max_left _ _).trans f1.le) (f2.trans lt)]
      exact F.read
    have cold : ¬Kind.solid (r.data (σ*c i) (T l)).kind := by
      have f : Control.firstRead (r.data (σ*c i) (T l)) :=
        Stage.initialized (Stage.late_valid ((le_mul_of_one_le_left zero_le (by norm_num)).trans_lt late) (here (K:=0) (by simp) (by omega) _ lv) born) born
      exact fun h => h.1.2 f.1
    rcases R.wakes X kn la eh ml li ik same (b:=T l) le_rfl (fun q a b => by obtain rfl := le_antisymm b a; exact born.1)
      (fun q a b => by obtain rfl := le_antisymm b a; exact cold) F.early with h|soft
    · exact done h
    refine absurd ?_ (plain (!J))
    exact young_safe r R.init R.up late lv (fun z hz q hq => here hz (by omega) q hq) born
      (fun q a b => (stand q a (b.trans_lt F.early)).1.1) soft (fun q a b => (stand q a (b.trans_lt F.early)).1.2)
      (fun q a b y near on => by
        have h := (stand q a (b.trans_lt F.early))
        exact fun e => h.2.1 y near on (h.1.2.trans e.symm)) tame F.lat F.dying
  have birth (h : ¬R.film.good (l-1) (c l)) : ¬r.present (σ*c i) (T (l-1)) ∧ Ten.birth r.M.L r.h (σ*c i) (T l) := by
    have P : Tinted r M (σ*c i) (T l) := (stand _ le_rfl lt).1
    have b := R.reel.born (i:=l-1) (x:=σ*c i) (d:=M) R.up R.start (by have := R.win _ g1 g2; omega) (by have := R.win _ g1 g2; omega) (by omega)
      (fun y hy q hq => R.guard _ g1 g2 y (by omega) q (hq.trans (R.reel.mono (by omega) le_rfl)))
      (R.cover _ g1 g2 _ (R.reel.strict (by omega) (by omega)) (R.reel.mono (by omega) le_rfl))
    rw [show l-1+1 = l by omega] at b
    rcases b P with b|b
    · rw [cl] at h
      exact absurd b h
    exact ⟨b.1,b.2.1⟩
  by_cases first : l = s+1
  swap
  · obtain ⟨a,b⟩ := birth (by
      have st := R.steady X (show m ≤ l-1 by omega) (by omega) (keep (l-1) (by omega) (by omega))
      rw [show l-1+1 = l by omega] at st
      rcases st with h|h
      · exact absurd ⟨by omega,by omega,h ▸ cl⟩ (least (l-1) (by omega))
      exact h.2)
    exact newborn a b
  subst first
  rcases nextS with h|⟨_,h⟩
  swap
  · obtain ⟨a,b⟩ := birth (by rw [show s+1-1 = s by omega]; exact h)
    exact newborn a b
  -- the front cell is the cell which made the last loss
  have eq : xs = σ*c i := by rw [←cl,h,flip R.pm]
  subst eq
  rcases S.cause with call|⟨germ,able,_⟩
  · exact ⟨s+1,by omega,by omega,.inl (count _ (by omega) (by omega)),_,vs,
      (R.reel.strict (Nat.succ_pos s) (by omega)).trans S.lag,S.early.le,call.1,call.2.1,S.ink,S.stays,.inl h.symm⟩
  have sv : vs ≤ v := by
    by_contra! no
    have e : r.data (σ*c i) vs = r.data (σ*c i) v := congrArg (fun s => (r.cell s).2) (F.flat _ no.le (S.early.trans lt))
    rw [e] at germ
    exact Kind.noConfusion (germ.symm.trans F.lat)
  have H0 : (0:ℝ) ≤ (r.M.P.upper:ℝ) := NNReal.coe_nonneg _
  have far : vs+29*r.M.P.upper < v := by
    by_contra! no
    exact Kind.noConfusion ((germ_stays r sv no (here (K:=0) (by simp) (by omega)) able germ).symm.trans F.lat)
  have uv : T (s+1)+5*r.M.P.upper ≤ v := by
    have h := S.lag
    rw [←NNReal.coe_lt_coe] at far h
    rw [←NNReal.coe_le_coe]
    push_cast at far h ⊢
    linarith
  rcases R.wakes X kn la eh ml li ik same (b:=vs) S.early.le S.stays (fun q a b => by
      have g := germ_stays r a ((b.trans S.lag.le).trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _))
        (fun q' hq => here (K:=0) (by simp) (by omega) q' ((hq.trans b).trans (le_self_add.trans uv))) able germ
      exact fun k => k.2 g) F.early with h|soft
  · exact done h
  refine absurd ?_ (plain (!J))
  have back : Ten.nearSide r.M.B (σ*c i) (!J) (σ*c s) := side_back r S.near
  have off : σ*c s ≠ Ten.shift (σ*c i) (!J) r.M.B := by
    rw [flip R.pm] at wideS
    rcases R.sign with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Ten.shift,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have dist : |σ*c i-σ*c s| ≤ 2*(r.M.B:ℤ) := side_dist r S.near
  have again : Traverse.encounter r (σ*c i) (!J) (T (s+1)) (T (s+1)+5*r.M.P.upper) := by
    refine refill r ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans late.le) S.early S.lag (fun y hy q hq => here hy (by omega) q (hq.trans uv))
      (by rwa [Bool.not_not]) back off (fun q hq qu => ?_) (fun q hq qu => ?_)
    · rcases le_total q vs with h|h
      · refine retired_old r ?_ (fun y hy a ha => R.guard _ k1 k2 y (by omega) a ((ha.trans S.early.le).trans (R.reel.mono (by omega) le_rfl)))
          S.read S.dying S.lat h (hq.le.trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _))
        have h := S.lag
        rw [←NNReal.coe_lt_coe] at late h hq ⊢
        push_cast at late h hq ⊢
        linarith
      change r.M.L.present (r.h _ q)
      rw [S.flat q h qu]; exact S.read
    rw [show r.data (σ*c s) q = r.data (σ*c s) vs from congrArg (fun s => (r.cell s).2) (S.flat q hq qu)]
    exact S.lat
  refine sender_safe' R.init ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans_lt late) S.lag sv (fun z hz q hq => here hz (by omega) q hq)
    able germ (fun y near => ?_) again (fun q a b => ?_) soft (fun q a b => (stand q a (b.trans_lt F.early)).2.1) F.lat
  · by_cases ys : y = σ*c s
    · subst ys
      exact ⟨_,S.early.le,le_rfl,S.gone⟩
    refine ⟨vs,le_rfl,S.early.le,fun on => ?_⟩
    have cx := S.stays vs le_rfl S.early.le
    obtain ⟨n1,n2⟩ := R.inner.mp near
    obtain ⟨m1,m2⟩ := R.inner.mp back
    have ne : σ*y ≠ σ*(σ*c s) := fun e => ys (by
      have := congrArg (σ*·) e
      simpa only [flip R.pm] using this)
    have := R.legal on cx n2
    have := R.legal S.read cx m2
    rcases lt_or_gt_of_ne ne with o|o
    · have := R.legal on S.read o; omega
    have := R.legal S.read on o; omega
  rcases le_total q (T (s+1)) with h|h
  · exact S.stays q a h
  exact (stand q h (b.trans_lt F.early)).1.1

/-- After a loss the front cell is on another grid. -/
theorem Run.off {i : ℕ} (mi : m ≤ i) (ik : i < k) (lost : ¬R.film.good (i+1) (c i)) : ¬(r.M.B:ℤ) ∣ c (i+1)-c i := by
  obtain ⟨_,x,_,w1,w2,next⟩ := R.fall X kn la eh mi ik lost
  have w := R.width
  rintro ⟨z,hz⟩
  rcases next with h|⟨h,_⟩
  · have a : 1 < z := by by_contra no; nlinarith
    nlinarith
  have a : 0 < z := by by_contra no; nlinarith
  nlinarith

#print axioms Run.hook
#print axioms Run.off
end
end Gacs.Paper.Frontier.HueFilm
