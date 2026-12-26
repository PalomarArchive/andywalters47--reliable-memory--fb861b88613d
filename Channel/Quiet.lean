module

public import Channel.High
public import Cont.Tallm
public import Cont.Highpass
public import Cont.Opening
public import Cont.Oldgone

/-! §21.4. **The quiet window of a short gap.** Two rows e and r stand. Within two periods there is a stretch of `10^15*Q` upper dwells in which
the end cell of e is in the first part of its period and no growth cell of either row stands in the gap. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i w₀ : ℕ} {lo : Time}

/-- A whole row on clean ground, from the date w₀ on. -/
structure Upstand (j : Stage p d) (z : ℤ) (lo : Time) (a w₀ N : ℕ) : Prop where
  C : Clean j z a N
  A : armSites j z a N
  W : Window j z a N
  dry : j.rimClear z lo (date a N)
  l : lo+j.s.high < date a 0
  K : 4096 ≤ j.s.plan.K
  R : 10000000000000000 ≤ j.s.plan.R
  wide : 160000000000000000 ≤ j.s.Q
  late : 43*highN j.s ≤ w₀
  row : ∀ i, w₀ ≤ i → i ≤ N → whole j z a i

/-- The sizes of the parts of a period. -/
theorem vast (F : funded j.s) (R : 10000000000000000 ≤ j.s.plan.R) (K : 4096 ≤ j.s.plan.K) :
    1000000000000000000*j.s.Q ≤ j.s.compute ∧ j.s.compute+1000000000000000000*j.s.Q ≤ j.s.U := by
  have P1 : 1 ≤ j.s.next.P := by
    by_contra! h
    have h0 : j.s.next.P = 0 := by omega
    have h : 2*(shrinkAges+expandAges) ≤ j.s.plan.R*j.s.next.P := F
    have c2 : 2*(shrinkAges+expandAges) = 26400000000 := by decide
    rw [c2,h0] at h
    omega
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.plan.R*j.s.next.P*j.s.Q := ⟨_,rfl⟩
  have X1 : 10000000000000000*j.s.Q ≤ X := by
    rw [eX]; exact Nat.mul_le_mul_right _ (R.trans (Nat.le_mul_of_pos_right _ P1))
  have eU : j.s.U = (2*j.s.plan.K+1)*X+13*j.s.Q := by
    rw [eX]; unfold Level.U Level.stop Level.growing Level.process Level.compute; ring
  have eC : j.s.compute = j.s.plan.K*X := by rw [eX]; unfold Level.compute; ring
  have := Nat.mul_le_mul_right X K
  have e : (2*j.s.plan.K+1)*X = 2*(j.s.plan.K*X)+X := by ring
  rw [eU,eC,e]
  omega

theorem bare_le (F : funded j.s) (wide : 160000000000000000 ≤ j.s.Q) : bareN j ≤ 2000000000000000*(j.s.Q*highN j.s) := by
  have gp := grow_place F
  have hX := Nat.mul_le_mul_right (highN j.s) wide
  have two := two_le j
  have t : topN j ≤ 2000000000000*(j.s.Q*highN j.s)+2*highN j.s := by
    unfold topN
    have : 132*(j.s.U-2-(growAt j.s-j.s.Q))+737*j.s.Q+2 ≤ 2000000000000*j.s.Q+2 := by omega
    calc _ ≤ (2000000000000*j.s.Q+2)*highN j.s := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have r : roundM j (11000000000000*j.s.Q) = 2819*highN j.s+(1452000000001005*(j.s.Q*highN j.s)+138*highN j.s)+
      (1000000000*(j.s.Q*highN j.s)+(5*(8151000000000*highN j.s)+2*(topN j+(136*(j.s.Q*highN j.s)+136*highN j.s)))) := by
    unfold roundM passM topM cutN mendN healN passN; ring
  have e : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  unfold bareN calmN burst spanN warmup Window.seekN
  rw [r,e]
  omega

theorem bare_ge : 2*highN j.s ≤ bareN j := by unfold bareN calmN; omega

/-- The length of the quiet window. -/
def quietN (j : Stage p d) : ℕ := 1000000000000000*(j.s.Q*highN j.s)

/-- The dates up to the quiet window. -/
def waitN (j : Stage p d) : ℕ := 2*((132*j.s.U+10000000000000000*j.s.Q)*highN j.s)+20000000000000000*(j.s.Q*highN j.s)

namespace Upstand
variable (S : Upstand j z lo a w₀ N)
include S

theorem thaws : Thaws j z a N := thaws_of S.dry S.l

theorem cold (h : w₀+2818*highN j.s ≤ i) (iN : i ≤ N) : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0 :=
  S.thaws w₀ i h iN fun q x y => S.row q x (by omega)

theorem site (k0 : 0 ≤ k) (kQ : k < j.s.Q) : Ext.Site j (pt j z k) a N := ext_site (S.C.rowsites k k0 kQ)

/-- Ages rise by at most one for each lower dwell. -/
theorem slow (h : w₀+2818*highN j.s ≤ m) (mn : m ≤ n) (nN : n ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) {r : ℕ} (soon : n ≤ m+r*lowN j.s) :
    rowAge j z a k n ≤ rowAge j z a k m+r :=
  S.W.slow_by (S.site k0 kQ) (by have := S.late; omega) k0 kQ mn nN (fun i x y => (S.row i (by omega) (by omega)).claims k0 kQ)
    (fun i x y => S.cold (by omega) (by omega) k k0 kQ) soon

/-- Below the last age the ages do not fall. -/
theorem mono (h : w₀+2818*highN j.s ≤ m) (mn : m ≤ n) (nN : n ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (low : ∀ i, m ≤ i → i ≤ n → rowAge j z a k i+1 < j.s.U) : rowAge j z a k m ≤ rowAge j z a k n := by
  induction n, mn using Nat.le_induction with
  | base => exact le_rfl
  | succ n mn ih =>
    have := ih (by omega) fun i x y => low i x (by omega)
    have l := low n mn (by omega)
    have := S.late
    rcases S.W.age_walk (by omega) nN k0 kQ ((S.row n (by omega) (by omega)).claims k0 kQ) ((S.row (n+1) (by omega) nN).claims k0 kQ)
      (S.cold (by omega) (by omega) k k0 kQ) with e|e|e <;> omega

/-- **From low ages on the row first passes g within one climb.** -/
theorem first (h : w₀+2818*highN j.s ≤ m) {g : ℕ} (gU : g+2 < j.s.U)
    (low : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k m ≤ g) (room : m+(132*g+1550*j.s.Q+1300)*highN j.s ≤ N) :
    ∃ q, m < q ∧ q ≤ m+(132*g+1550*j.s.Q+1300)*highN j.s ∧ (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k q ≤ g+1) ∧
      ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ rowAge j z a k q = g+1 := by
  have two := two_le j
  have H := highN_pos j
  have L := S.late
  generalize eC : (132*g+1550*j.s.Q+1300)*highN j.s = V at room ⊢
  have ex : ∃ q, m ≤ q ∧ q ≤ m+V ∧ ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ g < rowAge j z a k q := by
    by_contra! all
    have Ln : Lined j z a m (m+V) := ⟨fun i x y k k0 kQ => ⟨(S.row i (by omega) (by omega)).claims k0 kQ,S.cold (by omega) (by omega) k k0 kQ,.inr (by
        have := all i x y k k0 kQ
        unfold rowAge at this
        omega)⟩,fun i x y => .inr fun k k0 kQ => by have := all i x y k k0 kQ; omega⟩
    have := (S.W.trunc room).row_climbs Ln (by omega) (fun b k kQ => site_trunc (S.A b k kQ) room) (A := g) (k := 0) (n := m+V)
      (by omega) (by omega) (by rw [← eC]) le_rfl
    have := all (m+V) (by omega) le_rfl 0 le_rfl (by omega)
    rw [Nat.cast_zero] at *
    omega
  obtain ⟨⟨m1,q1,k,k0,kQ,hi⟩,min⟩ := And.intro (Nat.find_spec ex) fun i (h : i < Nat.find ex) => Nat.find_min ex h
  generalize Nat.find ex = q at *
  have mq : m < q := by
    rcases Nat.lt_or_ge m q with h|h
    · exact h
    obtain rfl : q = m := by omega
    have := low k k0 kQ
    omega
  obtain ⟨q,rfl⟩ : ∃ q', q = q'+1 := ⟨q-1,by omega⟩
  have before (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : rowAge j z a k q ≤ g := by
    by_contra! b
    exact min q (by omega) ⟨by omega,by omega,k,k0,kQ,b⟩
  have all (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : rowAge j z a k (q+1) ≤ g+1 := by
    have := before k k0 kQ
    rcases S.W.age_walk (by omega) (by omega) k0 kQ ((S.row q (by omega) (by omega)).claims k0 kQ) ((S.row (q+1) (by omega) (by omega)).claims k0 kQ)
      (S.cold (by omega) (by omega) k k0 kQ) with e|e|e <;> omega
  exact ⟨q+1,mq,q1,all,k,k0,kQ,by have := all k k0 kQ; omega⟩

/-- **A high row turns soon.** -/
theorem turns {M : ℕ} (h : w₀+2818*highN j.s ≤ m) (late : j.s.Q*(266*highN j.s) ≤ m) (far : 14000000000*j.s.Q ≤ M) (roomU : M+11*j.s.Q < j.s.U)
    (above : j.s.compute+M+272*j.s.Q < j.s.U) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k m+M) (long : m+passM j (M+j.s.Q) ≤ N) :
    ∃ i, m ≤ i ∧ i ≤ m+passM j (M+j.s.Q) ∧ young j z a i :=
  rolls_high_far far roomU above (S.W.trunc long) (by have := S.late; omega) late (fun i x y => S.row i (by omega) (by omega))
    (fun i x y => S.cold (by omega) (by omega)) (fun b k kQ => site_trunc (S.A b k kQ) long) k0 kQ high le_rfl

/-- **A date without arms**, within one period, with the ages around it: near the end of the period, and below the growth ages for a long time. -/
theorem bald_ages (h : w₀+2818*highN j.s ≤ m) (late : j.s.Q*(266*highN j.s) ≤ m) (room : m+(132*j.s.U+10000000000000000*j.s.Q)*highN j.s ≤ N) :
    ∃ n, m ≤ n ∧ n ≤ m+(132*j.s.U+10000000000000000*j.s.Q)*highN j.s ∧
      (∀ i, n ≤ i → i ≤ n+2*highN j.s → ∀ D c, ¬Ext.onAt j (endOf j z D) D a c i) ∧
      m+20*highN j.s ≤ n ∧ ∀ i, n ≤ i+20*highN j.s → i ≤ n+2*highN j.s → ∀ k : ℤ, 0 ≤ k → k < j.s.Q →
        j.s.U ≤ rowAge j z a k i+21000000000000000*j.s.Q ∧ rowAge j z a k i+15000000000000000*j.s.Q ≤ j.s.U := by
  have two := two_le j
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have H := highN_pos j
  have ⟨v1,v2⟩ := vast S.C.fund S.R S.K
  have gp := grow_place S.C.fund
  have rat := ratio j.s
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have hX : 160000000000000000*highN j.s ≤ X := by rw [eX]; exact Nat.mul_le_mul_right _ S.wide
  -- the level g
  obtain ⟨M,eM⟩ : ∃ M, M = 20000013200000000*j.s.Q := ⟨_,rfl⟩
  obtain ⟨g,eg⟩ : ∃ g, g+M = j.s.U := ⟨j.s.U-M,by omega⟩
  have pm : passM j (M+j.s.Q) = 132*(M*highN j.s)+1005*X+138*highN j.s := by unfold passM topM; rw [eX]; ring
  have cl : (132*g+1550*j.s.Q+1300)*highN j.s = 132*(g*highN j.s)+1550*X+1300*highN j.s := by rw [eX]; ring
  have per : (132*j.s.U+10000000000000000*j.s.Q)*highN j.s = 132*(g*highN j.s)+132*(M*highN j.s)+10000000000000000*X := by rw [← eg,eX]; ring
  have bare := bare_le S.C.fund S.wide
  rw [← eX] at bare
  rw [per] at room ⊢
  -- low ages
  obtain ⟨m₁,x1,x2,low⟩ : ∃ m₁, m ≤ m₁ ∧ m₁ ≤ m+passM j (M+j.s.Q) ∧ ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k m₁ ≤ g := by
    by_cases hi : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ g < rowAge j z a k m
    · obtain ⟨k,k0,kQ,hi⟩ := hi
      obtain ⟨i,y1,y2,y⟩ := S.turns (M := M) h late (by omega) (by omega) (by omega) k0 kQ (by omega) (by omega)
      exact ⟨i,y1,y2,fun k k0 kQ => (y.1 k k0 kQ).trans (by omega)⟩
    · push Not at hi
      exact ⟨m,le_rfl,by omega,hi⟩
  obtain ⟨q,q1,q2,top,k₁,k0,kQ,hk⟩ := S.first (m := m₁) (g := g) (by omega) (by omega) low (by omega)
  rw [cl] at q2
  have flat := profile_flat (S.row q (by omega) (by omega)) k0 kQ (by omega) (by omega) j.s.Q le_rfl
  have bot (k : ℤ) (k0' : 0 ≤ k) (kQ' : k < j.s.Q) : g+1 ≤ rowAge j z a k q+j.s.Q := by
    have := (flat k k0' kQ' (abs_le.mpr ⟨by omega,by omega⟩)).2
    omega
  -- the ages over the next strip
  have up (i : ℕ) (hi : i ≤ bareN j+2*highN j.s) (k : ℤ) (k0' : 0 ≤ k) (kQ' : k < j.s.Q) : rowAge j z a k (q+i) ≤ g+1+4500000000000000*j.s.Q := by
    have := S.slow (m := q) (n := q+i) (r := 4500000000000000*j.s.Q) (by omega) (by omega) (by omega) k0' kQ' (by
      have e : 4500000000000000*j.s.Q*lowN j.s = 1500000000000000*(j.s.Q*(3*lowN j.s)) := by ring
      have := Nat.mul_le_mul_left j.s.Q (show 2*highN j.s ≤ 3*lowN j.s by omega)
      have e2 : j.s.Q*(2*highN j.s) = 2*X := by rw [eX]; ring
      omega)
    have := top k k0' kQ'
    omega
  have down (i : ℕ) (hi : i ≤ bareN j+2*highN j.s) (k : ℤ) (k0' : 0 ≤ k) (kQ' : k < j.s.Q) : g+1 ≤ rowAge j z a k (q+i)+j.s.Q :=
    (bot k k0' kQ').trans (Nat.add_le_add_right (S.mono (m := q) (n := q+i) (by omega) (by omega) (by omega) k0' kQ' (fun i' a1 a2 => by
      have := up (i'-q) (by omega) k k0' kQ'
      rw [show q+(i'-q) = i' by omega] at this
      omega)) _)
  have b20 : 20*highN j.s ≤ bareN j := by unfold bareN spanN; omega
  refine ⟨q+bareN j,by omega,by omega,fun n' n1 n2 D c on => ?_,by omega,fun i i1 i2 k k0 kQ => ?_⟩
  swap
  · obtain ⟨i,rfl⟩ : ∃ i', i = q+i' := ⟨i-q,by omega⟩
    have := up i (by omega) k k0 kQ
    have := down i (by omega) k k0 kQ
    constructor <;> omega
  obtain ⟨n,rfl⟩ : ∃ n, n' = q+n := ⟨n'-q,by omega⟩
  have rN : q+n ≤ N := by omega
  have sh (i : ℕ) : date (a+q) i = date a (q+i) := SteadyBirth.date_shift ..
  have age (i : ℕ) : Ext.ageAt j (endOf j z D) D (a+q) 0 i = rowAge j z a (if D then (j.s.Q:ℤ)-1 else 0) (q+i) := by
    unfold Ext.ageAt Ext.ageOf rowAge
    rw [sh]
    have : Ext.spot j (endOf j z D) D ((0:ℕ):ℤ) = pt j z (if D then (j.s.Q:ℤ)-1 else 0) := by unfold Ext.spot endOf pt; simp
    rw [this]
    rfl
  have e0 : 0 ≤ (if D then (j.s.Q:ℤ)-1 else 0) := by split_ifs <;> omega
  have eQ : (if D then (j.s.Q:ℤ)-1 else 0) < j.s.Q := by split_ifs <;> omega
  refine (S.C.part rN).armless (fun b k kQ => site_trunc (S.A.shift (r := q) (by omega) b k kQ) (by omega))
    (fun x rx v h h' => S.dry x rx v h (h'.trans (by rw [sh]; exact date_le.mpr rN)))
    (S.l.trans_le (by rw [sh]; exact date_le.mpr (by omega))) S.K S.wide (D := D) (n := n) (by omega) le_rfl (fun i hi _ => ?_) (fun i _ hi _ => ?_) c ?_
  · rw [age]; have := up i (by omega) _ e0 eQ; omega
  · rw [age]; have := down i (by omega) _ e0 eQ; omega
  · unfold Ext.onAt at on ⊢; rwa [sh]

/-- **A date without arms**, within one period. -/
theorem bald (h : w₀+2818*highN j.s ≤ m) (late : j.s.Q*(266*highN j.s) ≤ m) (room : m+(132*j.s.U+10000000000000000*j.s.Q)*highN j.s ≤ N) :
    ∃ n, m ≤ n ∧ n ≤ m+(132*j.s.U+10000000000000000*j.s.Q)*highN j.s ∧
      ∀ i, n ≤ i → i ≤ n+2*highN j.s → ∀ D c, ¬Ext.onAt j (endOf j z D) D a c i := by
  obtain ⟨n,x,y,z,_⟩ := S.bald_ages h late room
  exact ⟨n,x,y,z⟩

/-- **No growth arm on a side** after `bareN` dates of low ages, if the side was bald once. -/
theorem no_growth {D : Bool} {n₀ r : ℕ} (n0r : n₀ ≤ r) (early : highN j.s ≤ n₀) (none : ∀ c, ¬Ext.onAt j (endOf j z D) D a c n₀)
    (late : r+bareN j ≤ n) (nN : n ≤ N) (low : ∀ i, r ≤ i → i ≤ n → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ growAt j.s) (c : ℕ)
    (on : Ext.onAt j (endOf j z D) D a c n) : (j.data (Ext.spot j (endOf j z D) D (c:ℤ)) (date a n)).kind ≠ .growth D := by
  have two := two_le j
  refine S.C.no_growth S.A S.dry S.l S.K S.wide n0r early none late nN (fun i x y _ => ?_) on
  have e : Ext.ageAt j (endOf j z D) D a 0 i = rowAge j z a (if D then (j.s.Q:ℤ)-1 else 0) i := by
    unfold Ext.ageAt Ext.ageOf rowAge
    have : Ext.spot j (endOf j z D) D ((0:ℕ):ℤ) = pt j z (if D then (j.s.Q:ℤ)-1 else 0) := by unfold Ext.spot endOf pt; simp
    rw [this]
    rfl
  rw [e]
  exact low i x y _ (by split_ifs <;> omega) (by split_ifs <;> omega)

/-- Low ages after a turn, for a long time. -/
theorem after (h : w₀+2819*highN j.s ≤ i) (y : young j z a i) {r : ℕ} (rU : 2*j.s.Q+r+4 < j.s.U) (mn : i ≤ n) (soon : n ≤ i+r*lowN j.s) (nN : n ≤ N)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) : rowAge j z a k n ≤ j.s.Q+r :=
  (S.W.young_long S.thaws S.C.rowsites (by have := S.wide; omega) S.late h (fun i' x y => S.row i' x (by omega)) y rU n mn soon nN).2 k k0 kQ

end Upstand

/-- **The quiet window.** -/
theorem quiet {e r : ℤ} {lo' : Time} (E : Upstand j e lo a w₀ N) (R : Upstand j r lo' a w₀ N) (h : w₀+2819*highN j.s ≤ m)
    (late : j.s.Q*(266*highN j.s) ≤ m) (room : m+waitN j+quietN j ≤ N) :
    ∃ n₁ c, m ≤ n₁ ∧ n₁+2*highN j.s ≤ c ∧ c ≤ m+waitN j ∧
      (∀ i, n₁ ≤ i → i ≤ n₁+2*highN j.s → ∀ c, ¬Ext.onAt j (endOf j e true) true a c i) ∧ ∀ i, c ≤ i → i ≤ c+quietN j →
      (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j e a k i+j.s.Q ≤ j.s.compute) ∧
      (∀ c, Ext.onAt j (endOf j e true) true a c i → (j.data (Ext.spot j (endOf j e true) true (c:ℤ)) (date a i)).kind ≠ .growth true) ∧
      (∀ c, Ext.onAt j (endOf j r false) false a c i → (j.data (Ext.spot j (endOf j r false) false (c:ℤ)) (date a i)).kind ≠ .growth false) := by
  have two := two_le j
  have H := highN_pos j
  have ⟨v1,v2⟩ := vast E.C.fund E.R E.K
  have gp := grow_place E.C.fund
  have rat := ratio j.s
  have bare := bare_le E.C.fund E.wide
  have L := E.late
  unfold waitN quietN at *
  have hX := Nat.mul_le_mul_right (highN j.s) E.wide
  have Q3 := Nat.mul_le_mul_left j.s.Q (show 2*highN j.s ≤ 3*lowN j.s by omega)
  have q1 : j.s.Q*(2*highN j.s) = 2*(j.s.Q*highN j.s) := by ring
  have q2 : j.s.Q*(3*lowN j.s) = 3*(j.s.Q*lowN j.s) := by ring
  rw [q1,q2] at Q3
  -- dates without arms
  obtain ⟨n₁,a1,a2,ba⟩ := E.bald (m := m) (by omega) late (by omega)
  obtain ⟨n₂,b1,b2,bb⟩ := R.bald (m := m) (by omega) late (by omega)
  obtain ⟨n₃,c1,c2,c3⟩ : ∃ n₃, n₁ ≤ n₃ ∧ n₂ ≤ n₃ ∧ n₃ ≤ m+(132*j.s.U+10000000000000000*j.s.Q)*highN j.s :=
    ⟨max n₁ n₂,le_max_left _ _,le_max_right _ _,max_le a2 b2⟩
  -- the row e turns
  have ro : rollN j ≤ (132*j.s.U+10000000000000000*j.s.Q)*highN j.s := by
    have t : topN j ≤ (2000000000000*j.s.Q+2)*highN j.s := by unfold topN; exact Nat.mul_le_mul_right _ (by omega)
    have t2 : 132*(j.s.U-1402*j.s.Q)+1550*j.s.Q+1300 ≤ 132*j.s.U+1300 := by omega
    have t2 := Nat.mul_le_mul_right (highN j.s) t2
    have e1 : (132*j.s.U+10000000000000000*j.s.Q)*highN j.s = 132*(j.s.U*highN j.s)+10000000000000000*(j.s.Q*highN j.s) := by ring
    have e2 : (132*j.s.U+1300)*highN j.s = 132*(j.s.U*highN j.s)+1300*highN j.s := by ring
    have e3 : (2000000000000*j.s.Q+2)*highN j.s = 2000000000000*(j.s.Q*highN j.s)+2*highN j.s := by ring
    have e4 : (j.s.Q+1)*(136*highN j.s) = 136*(j.s.Q*highN j.s)+136*highN j.s := by ring
    unfold rollN passN
    omega
  generalize (132*j.s.U+10000000000000000*j.s.Q)*highN j.s = V at *
  generalize eX : j.s.Q*highN j.s = X at *
  obtain ⟨i,d1,d2,y⟩ := rolls (E.W.trunc (N' := n₃+rollN j) (by omega)) (m₀ := n₃) (by omega) (by omega) (fun i x y => E.row i (by omega) (by omega))
    (fun i x y => E.cold (by omega) (by omega)) (fun b k kQ => site_trunc (E.A b k kQ) (by omega)) le_rfl
  have fast : 10000000000000000*X ≤ 15000000000000000*j.s.Q*lowN j.s := by
    have : 15000000000000000*j.s.Q*lowN j.s = 5000000000000000*(3*(j.s.Q*lowN j.s)) := by ring
    omega
  have eage (n : ℕ) (x : i ≤ n) (x' : n ≤ i+10000000000000000*X) (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : rowAge j e a k n ≤ j.s.Q+15000000000000000*j.s.Q :=
    E.after (by omega) y (by omega) x (by omega) (by omega) k0 kQ
  -- the row r is low from a date ρ on
  obtain ⟨ρ,s1,s2,rage⟩ : ∃ ρ, i ≤ ρ ∧ ρ ≤ i+4000000000000000*X ∧ ∀ n, ρ ≤ n → n ≤ ρ+3000000000000000*X → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j r a k n ≤ growAt j.s := by
    by_cases hi : ∃ q, i ≤ q ∧ q ≤ i+3000000000000000*X ∧ ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ growAt j.s < rowAge j r a k q
    · obtain ⟨q,x1,x2,k,k0,kQ,hi⟩ := hi
      have pm : passM j (14000000000*j.s.Q+j.s.Q) = 1848000001005*X+138*highN j.s := by unfold passM topM; rw [← eX]; ring
      obtain ⟨ρ,y1,y2,y'⟩ := R.turns (m := q) (M := 14000000000*j.s.Q) (by omega) (by omega) le_rfl (by omega) (by omega) k0 kQ (by omega) (by omega)
      exact ⟨ρ,by omega,by omega,fun n x x' k k0 kQ => (R.after (r := 15000000000000000*j.s.Q) (by omega) y' (by omega) x (by omega) (by omega) k0 kQ).trans (by omega)⟩
    · push Not at hi
      exact ⟨i,le_rfl,by omega,fun n x x' k k0 kQ => hi n x (by omega) k k0 kQ⟩
  refine ⟨n₁,ρ+bareN j,a1,by have := bare_ge (j := j); omega,by omega,fun i x x' => ba i x x' true,fun n x x' => ⟨fun k k0 kQ => ?_,fun c on => ?_,fun c on => ?_⟩⟩
  · have := eage n (by omega) (by omega) k k0 kQ; omega
  · exact E.no_growth (n₀ := n₁) (r := ρ) (by omega) (by omega) (ba n₁ le_rfl (by omega) true) (by omega) (by omega) (fun q z1 z2 k k0 kQ => by
      have := eage q (by omega) (by omega) k k0 kQ; omega) c on
  · exact R.no_growth (n₀ := n₂) (r := ρ) (by omega) (by omega) (bb n₂ le_rfl (by omega) false) (by omega) (by omega) (fun q z1 z2 => rage q z1 (by omega)) c on

#print axioms quiet

end
end Gacs.Paper.SteadyBirth
