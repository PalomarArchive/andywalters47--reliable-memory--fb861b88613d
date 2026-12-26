module

public import Gacs.Paper.Frontier.HueWave

/-! §21.12. The outer rim. A wrong color reaches a new body only after a germ period or half a lower period of the next level, and
an arm reaches only one body further. From `start n` to `start (n+1)` it cannot come from the edge of the wide window to the inner
region through bodies. What remains is one statement about germs, `Border`: where no wrong arm or member stands, a wrong germ does
not go further than a short padding, neither from the hole nor from the outer side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)
variable {g : Goal} {j : MachineStage g} {y : ℤ} {v : Time} {D : Bool}

/-- An arm cell has an earlier member of its color in the body it was sent from. -/
theorem armOwned (init : j.startBirth)
    (kind : (j.data y v).kind = .growth D ∨ (j.data y v).kind = .channel D)
    (dry : ∀ o, |o-y| ≤ (j.s.Q:ℤ)*j.s.B → Dry (g:=g) j o v) :
    ∃ a : ℤ, -(j.s.Q:ℤ) ≤ a ∧ a < 2*j.s.Q ∧ ∃ u < v, ∃ y',
      Owned j (y-a*j.s.B) y' u (j.data y v).core.val.color := by
  have law : @Twelve.legal j.s (j.data y v).core.val.toHead := (j.data y v).core.property
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  let a := (j.data y v).repair.addr.val
  have rules : -(j.s.Q:ℤ) ≤ a ∧ a < 2*j.s.Q ∧ 0 ≤ a-sign D*j.s.Q ∧ a-sign D*j.s.Q < j.s.Q := by
    have both : usual j.s a ∧ Twelve.arm j.s D a := by
      rcases kind with k|k
      · have k' : (j.data y v).core.val.toHead.kind = .growth D := k
        have := law
        simp only [Twelve.legal,k'] at this
        exact this
      have k' : (j.data y v).core.val.toHead.kind = .channel D := k
      have := law
      simp only [Twelve.legal,k'] at this
      exact ⟨this.1,this.2.1⟩
    unfold usual Twelve.arm at both
    cases D <;> simp [sign] at both ⊢ <;> omega
  obtain ⟨lo,hi,kl,kh⟩ := rules
  obtain ⟨k,ke⟩ := Int.eq_ofNat_of_zero_le kl
  have ok : k < j.s.Q := by omega
  let o := y-(k:ℤ)*j.s.B
  have place : pitch j o k = y := by unfold pitch Nineteen.place o;ring
  have near : |o-y| ≤ (j.s.Q:ℤ)*j.s.B := by
    unfold o
    rw [show y-(k:ℤ)*j.s.B-y = -((k:ℤ)*j.s.B) by ring,abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ok.le) pos.le
  obtain ⟨u,uv,mem,raw,ink⟩ := armHome init (dry o near) (D:=D) ok
    (by rw [place];change a = _;omega) (by rw [place];exact kind)
  rw [place] at ink
  have owner := portOwned mem raw ink
  have home : behind j o D = y-a*j.s.B := by
    unfold behind o
    have : a = (k:ℤ)+sign D*j.s.Q := by omega
    rw [this];ring
  rw [home] at owner
  exact ⟨a,lo,hi,u,uv,_,owner⟩

/-- The sizes used here, on any stage. -/
theorem sizes' (j : MachineStage g) : 20000000000*j.s.Q ≤ j.s.U ∧ 1 ≤ j.s.U := by
  have a := Spine.Passage.Chain.Seen.sizes j.s (Sprout.funds j)
  have b := reach_modulus j.s
  omega

variable (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val)

/-- A member of a wrong color on the body of o. -/
def WrongHome (o : ℤ) (t : Time) : Prop := ∃ y d, d ≠ R.m.msg 0 ∧ Owned (lower R) o y t d

/-- No wrong member up to T on any body with its center place within Y. -/
def Cleared (Y : ℤ) (T : Time) : Prop :=
  ∀ o, |axis (g:=g) (lower R) o-R.x| ≤ Y → ∀ t ≤ T, ¬WrongHome R o t

theorem Cleared.mono {R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val} {Y Y' : ℤ} {T T' : Time}
    (c : Cleared R Y T) (y : Y' ≤ Y) (t : T' ≤ T) : Cleared R Y' T' :=
  fun o near _ le => c o (near.trans y) _ (le.trans t)

/-- The single remaining statement. Up to u no wrong arm or member stands within Y. Then every cell within Y-P and
beyond the padded hole has the message color at u. -/
def BorderAt (P : ℤ) : Prop :=
  ∀ l h : ℤ, l ≤ h → h-l ≤ 7*Lift21.span (Assembly.receiver.design g).plan R.n →
    3*(h-l) < Lift21.big (Assembly.receiver.design g).plan R.n → StartStrip R l h →
    ∀ Y : ℤ, 246*Lift21.big (Assembly.receiver.design g).plan R.n ≤ Y →
      Y ≤ 5340*Lift21.big (Assembly.receiver.design g).plan R.n →
    ∀ u : Time, (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) < u → byStart R u →
      (∀ y, |y-R.x| ≤ Y → ∀ v ≤ u, ¬Wrong R y v) →
      ∀ z, |z-R.x|+P ≤ Y → (z+P ≤ l ∨ h+P ≤ z) → (lower R).present z u →
        (lower R).hue ((lower R).h z u) = R.m.msg 0

def Border : Prop :=
  ∃ P : ℤ, (B (Assembly.receiver.design g).plan.R R.n:ℤ) ≤ P ∧
    4*P ≤ Lift21.big (Assembly.receiver.design g).plan R.n ∧ BorderAt R P

theorem metric : let s := (lower R).s
    (0:ℤ) < s.B ∧ 23*(s.B:ℤ) ≤ s.next.B ∧ (s.Q:ℤ)*s.B = s.next.B ∧
      2*(Twelve.center s*s.B) ≤ (s.next.B:ℤ) ∧ (s.next.B:ℤ) ≤ 2*(Twelve.center s*s.B)+s.B := by
  intro s
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have ratio : (s.Q:ℤ)*s.B = s.next.B := by exact_mod_cast (limits s).1.symm
  have wide : 23*(s.B:ℤ) ≤ s.next.B := by
    exact_mod_cast (Eleven.step (Assembly.receiver.design g).plan.large R.n).bigW
  refine ⟨pos,wide,ratio,?_,?_⟩
  · rw [←ratio,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold Twelve.center;omega) pos.le
  rw [←ratio,show 2*(Twelve.center s*(s.B:ℤ))+s.B = (2*Twelve.center s+1)*s.B by ring]
  exact mul_le_mul_of_nonneg_right (by unfold Twelve.center;omega) pos.le

variable {R} {P l h Y : ℤ} {T : Time}

theorem groundDry {o : ℤ} (near : |o-R.x| ≤ 5370*((lower R).s.next.B:ℤ)) (date : byStart R T) :
    Dry (g:=g) (lower R) o T := fun v vt i site => dryFar R near date v vt i site

/-- Where no body within Y has shown a wrong member, no wrong arm or member stands within Y less one and a half bodies. -/
theorem solidClear (init : (lower R).startBirth) (clear : Cleared R Y T)
    (top : Y ≤ 5340*((lower R).s.next.B:ℤ)) (date : byStart R T) (vt : v ≤ T)
    (near : 2*|y-R.x|+3*((lower R).s.next.B:ℤ)+2*((lower R).s.B:ℤ) ≤ 2*Y) : ¬Wrong R y v := by
  obtain ⟨pos,wide,ratio,ml,mh⟩ := metric R
  rintro ⟨⟨live,ng⟩,hue⟩
  have shift (a : ℤ) (lo : -((lower R).s.Q:ℤ) ≤ a) (hi : a ≤ 2*((lower R).s.Q:ℤ)) :
      |axis (g:=g) (lower R) (y-a*(lower R).s.B)-R.x| ≤ Y := by
    have l' := mul_le_mul_of_nonneg_right lo pos.le
    have h' := mul_le_mul_of_nonneg_right hi pos.le
    rw [neg_mul,ratio] at l'
    rw [mul_assoc,ratio] at h'
    have k := abs_le.mp (le_refl |y-R.x|)
    unfold axis
    generalize Twelve.center (lower R).s*((lower R).s.B:ℤ) = c at *
    generalize a*((lower R).s.B:ℤ) = e at *
    generalize |y-R.x| = f at *
    rw [abs_le]
    constructor <;> omega
  have arm (D : Bool) (kind : ((lower R).data y v).kind = .growth D ∨
      ((lower R).data y v).kind = .channel D) : False := by
    obtain ⟨a,lo,hi,u,uv,y',owner⟩ := armOwned (g:=g) (j:=lower R) init kind (fun o near' => by
      refine groundDry ?_ (vt.trans date)
      rw [ratio] at near'
      have := abs_sub_le o y R.x
      omega)
    exact clear _ (shift a lo hi.le) u (uv.le.trans vt) ⟨y',_,hue,owner⟩
  cases tag : ((lower R).data y v).kind with
  | vac => exact live.1 tag
  | latent => exact live.2 tag
  | germ => exact ng tag
  | growth D => exact arm D (.inl tag)
  | channel D => exact arm D (.inr tag)
  | member =>
    have law : @Twelve.legal (lower R).s ((lower R).data y v).core.val.toHead := ((lower R).data y v).core.property
    have tag' : ((lower R).data y v).core.val.toHead.kind = .member := tag
    have inn : innerAddr (lower R).s ((lower R).data y v).core.val.addr.val := by
      simpa [Twelve.legal,tag'] using law
    have lo : -((lower R).s.Q:ℤ) ≤ ((lower R).data y v).core.val.addr.val := by have := inn.1;omega
    have hi : ((lower R).data y v).core.val.addr.val ≤ 2*((lower R).s.Q:ℤ) := by
      have := inn.1;have := inn.2;omega
    exact clear _ (shift _ lo hi) v vt ⟨y,_,hue,⟨⟨rfl,tag⟩,rfl⟩⟩

/-- With `Border`, the cells there have the message color. -/
theorem cellClear (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) (init : (lower R).startBirth)
    (one : ((lower R).s.B:ℤ) ≤ P) (border : BorderAt R P) (le : l ≤ h)
    (width : h-l ≤ 7*Lift21.span (Assembly.receiver.design g).plan R.n)
    (small : 3*(h-l) < ((lower R).s.next.B:ℤ)) (strip : StartStrip R l h)
    (clear : Cleared R Y T) (low : 249*((lower R).s.next.B:ℤ) ≤ Y)
    (top : Y ≤ 5340*((lower R).s.next.B:ℤ)) (date : byStart R T) (vt : v ≤ T)
    (near : 2*|y-R.x|+2*P+3*((lower R).s.next.B:ℤ)+3*((lower R).s.B:ℤ) ≤ 2*Y)
    (off : y+P ≤ l ∨ h+P ≤ y) (on : (lower R).present y v) :
    (lower R).hue ((lower R).h y v) = R.m.msg 0 := by
  obtain ⟨pos,wide,_,_,_⟩ := metric R
  rcases le_or_gt v (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) with early|late
  · refine pastFar R big init strip y ?_ v early on ?_
    · change |y-R.x| ≤ 5370*((lower R).s.next.B:ℤ)
      omega
    change y+((lower R).s.B:ℤ) ≤ l ∨ h ≤ y
    omega
  let Y' := Y-(3*((lower R).s.next.B:ℤ)+2*((lower R).s.B:ℤ)+1)/2
  refine border l h le width small strip Y' ?_ ?_ v late (vt.trans date) ?_ y ?_ off on
  · change 246*((lower R).s.next.B:ℤ) ≤ Y'
    unfold Y';omega
  · change Y' ≤ 5340*((lower R).s.next.B:ℤ)
    unfold Y';omega
  · intro z nz u uv
    exact solidClear init clear top date (uv.trans vt) (by unfold Y' at nz;omega)
  unfold Y';omega

/-- One of the two end places of any body is beyond the padded hole. -/
theorem escapesFar (o : ℤ) (small : 3*(h-l) < ((lower R).s.next.B:ℤ)) (slim : 4*P ≤ ((lower R).s.next.B:ℤ)) :
    ∃ i < (lower R).s.Q, pitch (lower R) o i+P ≤ l ∨ h+P ≤ pitch (lower R) o i := by
  obtain ⟨pos,wide,ratio,_,_⟩ := metric R
  have size := (stages (lower R).s).1
  by_cases left : o+P ≤ l
  · refine ⟨0,by omega,.inl ?_⟩
    unfold pitch Nineteen.place
    push_cast; omega
  have last : (((lower R).s.Q-1:ℕ):ℤ)*((lower R).s.B:ℤ) =
      ((lower R).s.next.B:ℤ)-((lower R).s.B:ℤ) := by
    rw [Nat.cast_sub (by omega),sub_mul,ratio]; push_cast; ring
  refine ⟨(lower R).s.Q-1,by omega,.inr ?_⟩
  unfold pitch Nineteen.place
  rw [last]; omega

/-- A wrong member needs an earlier wrong cell at every place of its body. -/
theorem rowBefore (init : (lower R).startBirth) {o : ℤ} {t : Time} {d : Bool} (wrong : d ≠ R.m.msg 0)
    (dry : Dry (g:=g) (lower R) o t) (born : Cradle.Splice.First (lower R) o y t d) :
    ∃ u, u+1 ≤ t ∧ ∀ i < (lower R).s.Q, (lower R).present (pitch (lower R) o i) u ∧
      (lower R).hue ((lower R).h (pitch (lower R) o i) u) ≠ R.m.msg 0 := by
  obtain ⟨a,u,uz,_,prior,row⟩ := Spine.Passage.Chain.Seen.firstRow init dry born
  have one : (1:Time) ≤ (lower R).s.high := by
    change (1:Time) ≤ ((Eleven.upper (Assembly.receiver.design g).plan.R R.n:ℕ):Time)
    exact_mod_cast (show 1 ≤ Eleven.upper (Assembly.receiver.design g).plan.R R.n from
      (scales_pos (Assembly.receiver.design g).plan.large R.n).2.2)
  have q : (1:Time) ≤ (lower R).s.Q := by
    exact_mod_cast (show 1 ≤ (lower R).s.Q by have := reach_modulus (lower R).s;omega)
  have unit : (1:Time) ≤ 1033*((lower R).s.Q*(lower R).s.high) :=
    (one_le_mul_of_one_le_of_one_le q one).trans (le_mul_of_one_le_left zero_le (by norm_num))
  refine ⟨u,(add_le_add_right unit u).trans uz.le,fun i site => ?_⟩
  obtain ⟨⟨run,ink⟩,_⟩ := row i site
  have lag : a+(lower R).s.high < u := by
    refine lt_of_le_of_lt ?_ prior
    gcongr
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have live := (run u lag le_rfl).1.live
  exact ⟨((Assembly.receiver.design g).present _ _).mpr live.1,
    fun e => wrong ((ink u lag le_rfl).symm.trans e)⟩

/-- Up to `start n` every body is clear. -/
theorem baseClear (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) (init : (lower R).startBirth)
    (one : ((lower R).s.B:ℤ) ≤ P) (slim : 4*P ≤ ((lower R).s.next.B:ℤ))
    (small : 3*(h-l) < ((lower R).s.next.B:ℤ)) (strip : StartStrip R l h)
    (top : Y ≤ 5340*((lower R).s.next.B:ℤ)) :
    Cleared R Y (SelfOrg.start (Assembly.receiver.design g).plan R.n) := by
  obtain ⟨pos,wide,ratio,ml,mh⟩ := metric R
  rintro o near t ts ⟨x,d,wrong,owner⟩
  obtain ⟨y,z,zt,born⟩ := Cradle.Splice.first (lower R) owner
  have close : |o-R.x| ≤ 5341*((lower R).s.next.B:ℤ) := by
    unfold axis at near
    generalize Twelve.center (lower R).s*((lower R).s.B:ℤ) = c at *
    rw [abs_le] at near ⊢
    omega
  have date := (zt.trans ts).trans (startBefore R)
  obtain ⟨u,uz,row⟩ := rowBefore init wrong (groundDry (by omega) date) born
  obtain ⟨i,site,off⟩ := escapesFar (R:=R) o small slim
  obtain ⟨on,bad⟩ := row i site
  refine bad (pastFar R big init strip _ ?_ u ((le_self_add.trans uz).trans (zt.trans ts)) on ?_)
  · have lo : (0:ℤ) ≤ (i:ℤ)*(lower R).s.B := by positivity
    have hi : (i:ℤ)*(lower R).s.B ≤ (lower R).s.next.B := by
      rw [←ratio]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast site.le) pos.le
    change |o+(i:ℤ)*(lower R).s.B-R.x| ≤ 5370*((lower R).s.next.B:ℤ)
    rw [abs_le] at close ⊢
    omega
  change _+((lower R).s.B:ℤ) ≤ l ∨ _
  omega

/-- One step of the front. -/
theorem frontStep (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) (init : (lower R).startBirth)
    (one : ((lower R).s.B:ℤ) ≤ P) (slim : 4*P ≤ ((lower R).s.next.B:ℤ)) (border : BorderAt R P) (le : l ≤ h)
    (width : h-l ≤ 7*Lift21.span (Assembly.receiver.design g).plan R.n)
    (small : 3*(h-l) < ((lower R).s.next.B:ℤ)) (strip : StartStrip R l h) {T₁ T₂ : Time}
    (near : Cleared R (Y+(lower R).s.next.B) T₁) (far : Cleared R (Y+2*(lower R).s.next.B) T₂)
    (low : 270*((lower R).s.next.B:ℤ) ≤ Y) (top : Y+2*((lower R).s.next.B:ℤ) ≤ 5340*((lower R).s.next.B:ℤ))
    (date : byStart R T)
    (armFee : 2*T+3600*(((lower R).s.Q:Time)*(lower R).s.high) ≤ 2*T₁+(lower R).s.next.low)
    (germFee : T ≤ T₂+germPeriod (lower R).s) (order : T₂ ≤ T)
    (ring : ∀ a, Y-3*((lower R).s.next.B:ℤ) < |a-R.x| → |a-R.x| ≤ Y → a+P ≤ l ∨ h+P ≤ a) :
    Cleared R Y T := by
  obtain ⟨pos,wide,ratio,ml,mh⟩ := metric R
  suffices ∀ m : ℕ, ∀ t ≤ T, ⌊t⌋₊ = m → ∀ o, |axis (g:=g) (lower R) o-R.x| ≤ Y → ¬WrongHome R o t from
    fun o site t tT => this _ t tT rfl o site
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  rintro t tT date' o site ⟨x,d,wrong,owner⟩
  obtain ⟨y,z,zt,born⟩ := Cradle.Splice.first (lower R) owner
  have zT := zt.trans tT
  have close : |o-R.x| ≤ Y+(lower R).s.next.B := by
    unfold axis at site
    generalize Twelve.center (lower R).s*((lower R).s.B:ℤ) = c at *
    rw [abs_le] at site ⊢
    omega
  have dry : Dry (g:=g) (lower R) o z := groundDry (by omega) (zT.trans date)
  by_cases inside : |axis (g:=g) (lower R) o-R.x| ≤ Y-3*((lower R).s.next.B:ℤ)
  · obtain ⟨u,uz,row⟩ := rowBefore init wrong dry born
    obtain ⟨i,ok,off⟩ := escapesFar (R:=R) o small slim
    obtain ⟨on,bad⟩ := row i ok
    have uT : u ≤ T := (le_self_add.trans uz).trans zT
    have floor : ⌊u⌋₊ < m := by
      rw [←date']
      refine Nat.lt_of_succ_le (Nat.le_floor ?_)
      push_cast
      exact (add_le_add_left (Nat.floor_le zero_le) 1).trans (uz.trans zt)
    have before : Cleared R Y u := fun o' s' t' tu =>
      ih _ ((Nat.floor_mono tu).trans_lt floor) t' (tu.trans uT) rfl o' s'
    refine bad (cellClear big init one border le width small strip before (by omega) (by omega)
      (uT.trans date) le_rfl ?_ off on)
    have lo : (0:ℤ) ≤ (i:ℤ)*(lower R).s.B := by positivity
    have hi : (i:ℤ)*(lower R).s.B ≤ (lower R).s.next.B := by
      rw [←ratio]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ok.le) pos.le
    have bound : 2*|pitch (lower R) o i-R.x| ≤
        2*(Y-3*((lower R).s.next.B:ℤ))+(lower R).s.next.B+(lower R).s.B := by
      change 2*|o+(i:ℤ)*(lower R).s.B-R.x| ≤ _
      unfold axis at inside
      generalize Twelve.center (lower R).s*((lower R).s.B:ℤ) = c at *
      generalize (i:ℤ)*((lower R).s.B:ℤ) = e at *
      have := abs_le.mp inside
      rcases abs_cases (o+e-R.x) with ⟨q,_⟩|⟨q,_⟩ <;> rw [q] <;> omega
    omega
  have ground : ∀ i : Address (lower R).s, ∀ v ≤ z,
      Fourteen.guard (lower R).M (lower R).h (Pressure.body (lower R) (axis (g:=g) (lower R) o) i.val) v true := by
    intro i v vz
    refine strip_guard R ?_ (zT.trans date) v vz
    have r := i.property
    rw [Set.mem_Ico] at r
    have c0 := (stages (lower R).s).1
    have lo := mul_le_mul_of_nonneg_right (show -(3*((lower R).s.Q:ℤ)) ≤ i.val-Twelve.center (lower R).s by
      unfold Twelve.center;omega) pos.le
    have hi := mul_le_mul_of_nonneg_right (show i.val-Twelve.center (lower R).s ≤ 3*((lower R).s.Q:ℤ) by
      unfold Twelve.center;omega) pos.le
    rw [neg_mul,mul_assoc,ratio] at lo
    rw [mul_assoc,ratio] at hi
    change |axis (g:=g) (lower R) o+(i.val-Twelve.center (lower R).s)*(lower R).s.B-R.x| ≤
      5400*((lower R).s.next.B:ℤ)
    generalize (i.val-Twelve.center (lower R).s)*((lower R).s.B:ℤ) = e at *
    generalize axis (g:=g) (lower R) o = c at *
    rw [abs_le] at site ⊢
    omega
  have beside (D : Bool) : |axis (g:=g) (lower R) (behind (lower R) o D)-R.x| ≤ Y+(lower R).s.next.B ∧
      |behind (lower R) o D-R.x| ≤ 5370*((lower R).s.next.B:ℤ) := by
    unfold axis behind at *
    rw [ratio]
    generalize Twelve.center (lower R).s*((lower R).s.B:ℤ) = c at *
    rw [abs_le] at site close ⊢
    rw [abs_le]
    cases D <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> constructor <;> constructor <;> omega
  rcases wave init ground (fun D => groundDry (beside D).2 (zT.trans date)) dry born with
    ⟨v,fee,germ,ink⟩|⟨D,y',z',zz,first,fee⟩
  · have early : v ≤ T₂ := by
      have := fee.trans_le (zT.trans germFee)
      exact (lt_of_add_lt_add_right this).le
    refine wrong (ink.symm.trans (cellClear big init one border le width small strip far (by omega) (by omega)
      (order.trans date) early ?_ (ring _ (not_le.mp inside) site)
      (((Assembly.receiver.design g).present _ _).mpr (by
        change ((lower R).data (axis (g:=g) (lower R) o) v).kind ≠ .vac
        rw [germ];decide))))
    omega
  refine near _ (beside D).1 z' ?_ ⟨y',d,wrong,first.1⟩
  have a := zT
  rify at fee armFee a ⊢
  linarith only [fee,armFee,a]

/-- The front after k steps. Where it meets the hole it gives up six bodies once. -/
def front (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val) (l : ℤ) (k : ℕ) : ℤ :=
  if |l-R.x|+4*((lower R).s.next.B:ℤ) ≤ 5338*((lower R).s.next.B:ℤ)-k*((lower R).s.next.B:ℤ)
  then 5338*((lower R).s.next.B:ℤ)-k*((lower R).s.next.B:ℤ)
  else 5332*((lower R).s.next.B:ℤ)-k*((lower R).s.next.B:ℤ)

theorem frontRun (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R) (init : (lower R).startBirth)
    (one : ((lower R).s.B:ℤ) ≤ P) (slim : 4*P ≤ ((lower R).s.next.B:ℤ)) (border : BorderAt R P) (le : l ≤ h)
    (width : h-l ≤ 7*Lift21.span (Assembly.receiver.design g).plan R.n)
    (small : 3*(h-l) < ((lower R).s.next.B:ℤ)) (strip : StartStrip R l h) {τ : Time}
    (unit : 2*τ+3600*(((lower R).s.Q:Time)*(lower R).s.high) = (lower R).s.next.low) (k : ℕ) (few : k ≤ 4590) :
    ∀ T, byStart R T → T ≤ SelfOrg.start (Assembly.receiver.design g).plan R.n+k*τ → Cleared R (front R l k) T := by
  obtain ⟨pos,wide,ratio,ml,mh⟩ := metric R
  have W : (0:ℤ) < (lower R).s.next.B := by omega
  have cost : 2*τ ≤ germPeriod (lower R).s := by
    have p := (lowerPeriod (lower R).s).1
    have f := (limits (lower R).s).2.2.2.1
    have up : 1 ≤ (lower R).s.U := by have := (sizes' (lower R));omega
    have q : (1:Time) ≤ (lower R).s.Q := by
      exact_mod_cast (show 1 ≤ (lower R).s.Q by have := reach_modulus (lower R).s;omega)
    have m : (lower R).s.low ≤ ((lower R).s.Q:Time)*(lower R).s.high :=
      f.trans (le_mul_of_one_le_left zero_le q)
    unfold germPeriod
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le up
    rw [hc] at p ⊢
    rw [Nat.add_sub_cancel_left]
    norm_num [_root_.Gacs.Paper.Twelve.p₁,_root_.Gacs.Paper.Twelve.p₀]
    push_cast at p
    rify at p m unit ⊢
    have low0 : (0:ℝ) ≤ (lower R).s.low := NNReal.coe_nonneg _
    linarith only [p,m,unit,low0]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
  intro T date bound
  have cap (i : ℕ) : front R l i ≤ 5338*((lower R).s.next.B:ℤ)-i*((lower R).s.next.B:ℤ) := by
    unfold front;split <;> omega
  have base (Y : ℤ) (top : Y ≤ 5340*((lower R).s.next.B:ℤ)) :=
    baseClear (Y:=Y) big init one slim small strip top
  cases k with
  | zero =>
    refine (base _ ((cap 0).trans (by push_cast;omega))).mono le_rfl ?_
    simpa using bound
  | succ k =>
  have drop : front R l (k+1)+(lower R).s.next.B ≤ front R l k := by
    unfold front
    push_cast
    rw [add_mul,one_mul]
    split <;> split <;> omega
  have small' : ((k:ℤ)+1)*((lower R).s.next.B:ℤ) ≤ 4590*((lower R).s.next.B:ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast few) W.le
  have nonneg : (0:ℤ) ≤ (k:ℤ)*((lower R).s.next.B:ℤ) := by positivity
  rw [add_mul,one_mul] at small'
  have size : 270*((lower R).s.next.B:ℤ) ≤ front R l (k+1) := by
    unfold front
    push_cast
    rw [add_mul,one_mul]
    split <;> omega
  have top := cap (k+1)
  push_cast at top
  rw [add_mul,one_mul] at top
  have dateOf (e : Time) : byStart R (T-e) := (tsub_le_self).trans date
  have n₁ : Cleared R (front R l (k+1)+(lower R).s.next.B) (T-τ) := by
    refine (ih k (Nat.lt_succ_self k) (by omega) _ (dateOf τ) ?_).mono drop le_rfl
    rw [tsub_le_iff_right]
    push_cast at bound
    rw [add_mul,one_mul,←add_assoc] at bound
    exact bound
  have n₂ : Cleared R (front R l (k+1)+2*(lower R).s.next.B) (T-2*τ) := by
    cases k with
    | zero =>
      have first : front R l (0+1) ≤ 5337*((lower R).s.next.B:ℤ) :=
        (cap (0+1)).trans (by push_cast;omega)
      refine (base _ (by omega)).mono le_rfl ?_
      rw [tsub_le_iff_right]
      refine bound.trans (add_le_add_right ?_ _)
      push_cast
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    | succ i =>
    have drop' : front R l (i+1)+(lower R).s.next.B ≤ front R l i := by
      unfold front
      push_cast
      rw [add_mul,one_mul]
      split <;> split <;> omega
    refine (ih i (by omega) (by omega) _ (dateOf (2*τ)) ?_).mono (by omega) le_rfl
    rw [tsub_le_iff_right]
    refine bound.trans_eq ?_
    push_cast
    ring
  refine frontStep big init one slim border le width small strip n₁ n₂ size (by omega) date ?_ ?_ tsub_le_self ?_
  · have a : T ≤ T-τ+τ := le_tsub_add
    rify at a unit ⊢
    linarith only [a,unit]
  · exact le_tsub_add.trans (add_le_add_right cost _)
  intro a outer inner
  have near : |a-R.x| ≤ |a-l|+|l-R.x| := abs_sub_le a l R.x
  have back : |l-R.x| ≤ |a-l|+|a-R.x| := by
    have := abs_sub_le l a R.x
    rwa [abs_sub_comm l a] at this
  by_contra! hole
  have tight : |a-l| < (lower R).s.next.B := by
    rw [abs_lt]
    constructor <;> omega
  unfold front at outer inner
  push_cast at outer inner
  split at outer <;> omega

/-- `NoFirst` follows from `Border`. -/
theorem noFirst_of_border (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R)
    (init : (lower R).startBirth) (border : Border R) : NoFirst R := by
  obtain ⟨P,one,slim,border⟩ := border
  refine ⟨P,one,slim,?_⟩
  intro l h le width small strip _ z at' u after date on _
  obtain ⟨pos,wide,ratio,ml,mh⟩ := metric R
  let M := ((lower R).s.Q:Time)*(lower R).s.high
  have grow : 400000*M ≤ (lower R).s.next.low := by
    have p := (lowerPeriod (lower R).s).2
    have f := (limits (lower R).s).2.2.2.2
    have s := sizes' (lower R)
    have a : ((20000000000*(lower R).s.Q:ℕ):Time) ≤ ((66*(lower R).s.U:ℕ):Time) := by
      exact_mod_cast (show 20000000000*(lower R).s.Q ≤ 66*(lower R).s.U by omega)
    have b := mul_le_mul_of_nonneg_right a (show 0 ≤ (lower R).s.low from zero_le)
    have c := mul_le_mul_of_nonneg_left f (show 0 ≤ ((lower R).s.Q:Time) from zero_le)
    have e : 0 ≤ ((lower R).s.Q:Time)*(lower R).s.low := zero_le
    unfold M
    push_cast at b p
    rify at b c e p ⊢
    linarith only [b,c,e,p]
  let τ := ((lower R).s.next.low-3600*M)/2
  have room : 3600*M ≤ (lower R).s.next.low := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans grow
  have unit : 2*τ+3600*M = (lower R).s.next.low := by
    unfold τ
    rw [mul_div_cancel₀ _ (by norm_num : (2:Time) ≠ 0),tsub_add_cancel_of_le room]
  have enough : u ≤ SelfOrg.start (Assembly.receiver.design g).plan R.n+(4590:ℕ)*τ := by
    have a := date.trans (growthSpan R)
    have pos : 0 ≤ M := zero_le
    rw [Nat.cast_ofNat]
    clear_value τ M
    rify at a unit grow pos ⊢
    linarith only [a,unit,grow,pos]
  have run := frontRun big init one slim border le width small strip unit 4590 le_rfl u date enough
  refine cellClear big init one border le width small strip run ?_ ?_ date le_rfl ?_ at'.2 on
  · unfold front;push_cast;split <;> omega
  · unfold front;push_cast;split <;> omega
  have near : |z-R.x| ≤ 240*((lower R).s.next.B:ℤ) := at'.1
  have slim' : 4*P ≤ ((lower R).s.next.B:ℤ) := slim
  unfold front;push_cast;split <;> omega

#print axioms noFirst_of_border

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
