module

public import Cont.Wideland
public import Cont.Beyond
public import Cont.Leftsend

/-! **A base left of the target which keeps bidding makes the target stand**, on dry ground. The stretch of the sender ends at i. The arm
strip starts at r, long before; from m₀ on every overlapping base is bare and each row beyond the target is in order. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {A lo : Time} {a N T r₀ F E : ℕ}

/-- The zone of a later strip, read from a later time. -/
theorem Dryzone.later {p : Design} {d : ℝ} {j : Stage p d} {r n : ℕ} {lo' : Time} (D : Dryzone j x a N lo) (h : r+n ≤ N) (le : lo ≤ lo')
    (st : lo'+57000000*j.s.high ≤ date a r) : Dryzone j x (a+r) n lo' where
  fund := D.fund
  warm := by have := D.warm; omega
  start := by rw [date_shift]; exact st
  dry := fun w l u t t1 t2 => (D.part h).dry w l u t (le.trans_lt t1) t2

theorem clear_size {p : Design} {d : ℝ} {j : Stage p d} (F : funded j.s) (one : 210*highN j.s ≤ j.s.Q*highN j.s) :
    Ext.clearN j ≤ 4000000000000*(j.s.Q*highN j.s) := by
  have s8 : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have life : Ext.shortlife j ≤ (1366800002000*j.s.Q)*highN j.s := by
    have cut := F.fit.2
    have rm := Ext.room F
    have q := (Twelve.stages j.s).1
    have c : shrinkAges = 10200000000 := rfl
    rw [c] at cut
    have gs : growAt j.s ≤ stopAt j.s := Nat.sub_le _ _
    unfold Ext.shortlife
    refine Ext.life_sum (V := j.s.U-1-(stopAt j.s-j.s.Q+1)) ?_ (by omega) q
    unfold due
    have m := min_le_right (j.s.U-1-(stopAt j.s-j.s.Q+1)+j.s.Q-1) j.s.Q
    omega
  have e : (1366800002000*j.s.Q)*highN j.s = 1366800002000*(j.s.Q*highN j.s) := by ring
  unfold Ext.clearN
  omega

/-- **No cell beyond the target asks for a member toward a left sender.** -/
theorem Wideland.beyond (S : Wideland j x A lo a N T r₀ F E) {l : Bool} (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j o l t)
    (o1 : x-(j.s.next.B:ℤ) ≤ o) (o2 : o ≤ x+(j.s.next.B:ℤ)) {m₀ N₁ : ℕ} (from₀ : F ≤ m₀) (to₀ : N₁+600*(j.s.Q*highN j.s) ≤ E)
    (empty : ∀ n, m₀ ≤ n → n ≤ N₁ → ∀ z, |z-x| < (j.s.next.B:ℤ) → bare j z (date a n))
    {y : ℤ} (y0 : x+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < x+(j.s.Q:ℤ)*j.s.B+2*j.s.B) {q : Time} (l : date a m₀ ≤ q) (h : q ≤ date a N₁)
    (see : glimpsed j.M j.h (x+(j.s.Q:ℤ)*j.s.B-j.s.B) true y q) : ¬announces (j.readControl y q) false := by
  have B := wide_body j
  have ro := S.room
  have od := S.order
  refine east_of (m₀ := m₀) (N₁ := N₁) (N := E) (by omega)
    (fun z z1 z2 => S.due.clean (by rw [← B.2.2] at z1; linarith [B.1]) (by rw [← B.2.2] at z2; linarith [B.1]))
    (fun z z1 z2 n n1 n2 => ?_) (fun n n1 n2 z h => empty n n1 n2 z (by rwa [B.2.2])) y0 y1 l h see
  rw [← B.2.2] at z1 z2
  exact S.D.tidy S.R4 S.R5 S.LO S.K S.wide S.back (S.support bids) (z := z) (by linarith) (by linarith [B.1])
    (by linarith [B.1]) (by linarith) ((S.opened (z := z) (by linarith [B.1]) (by linarith [B.1])).imp (fun h => by omega) fun h i k => h _ (date_le.mpr k))
    n (by omega) (by omega) (by omega)

/-- The dates of the arm strip of a sender: the stretch goes from m to i, the strip starts at r, the bodies are bare from r+m₁ on. -/
structure Timing (j : Stage (Assembly.receiver.design g) g.val) (T r₀ F E m i r m₁ N₁ N₂ : ℕ) : Prop where
  last : i = r+N₁
  low : N₁ = earlyN j+m₁+4000*(j.s.Q*highN j.s)
  calm : bareN j+1000*(j.s.Q*highN j.s)+Ext.clearN j ≤ m₁
  clear : Ext.clearN j ≤ m₁
  soon : F ≤ r+m₁
  tidy : F ≤ r+m₁
  begun : T+533*(j.s.Q*highN j.s) ≤ r+m₁
  long : N₁+7000000000000*(j.s.Q*highN j.s) ≤ N₂
  size : N₂ ≤ 4000000000000000*(j.s.Q*highN j.s)
  fit : r+N₂+warmup j+600*(j.s.Q*highN j.s) ≤ E
  old : m+57000000*highN j.s ≤ r
  back : r₀ ≤ r

/-- The dates of an arm strip which ends with a given stretch. -/
theorem Wideland.timing_of (S : Wideland j x A lo a N T r₀ F E) {m i : ℕ} (low : F+earlyN j+4000*(j.s.Q*highN j.s) ≤ i)
    (high : i+7000000001000*(j.s.Q*highN j.s) ≤ E) (up : m+2*highN j.s+lowN j.s.next ≤ i) :
    ∃ r m₁ N₁ N₂, Timing j T r₀ F E m i r m₁ N₁ N₂ := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have cs := clear_size S.D.fund (by omega)
  have rp := S.ripe
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have wu : warmup j = 50*highN j.s := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have ra := ratio j.s.next
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = bareN j+1000*(j.s.Q*highN j.s)+Ext.clearN j := ⟨_,rfl⟩
  obtain ⟨N₁,hN₁⟩ : ∃ N₁, N₁ = earlyN j+4000*(j.s.Q*highN j.s)+m₁ := ⟨_,rfl⟩
  obtain ⟨r,hr⟩ : ∃ r, i = r+N₁ := ⟨i-N₁,by omega⟩
  exact ⟨r,m₁,N₁,N₁+7000000000000*(j.s.Q*highN j.s),hr,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega⟩

/-- **The end cell of the sender is young until the arm is due.** -/
theorem Wideland.young (S : Wideland j x A lo a N T r₀ F E) {m i r m₁ N₁ N₂ : ℕ} (Z : Timing j T r₀ F E m i r m₁ N₁ N₂)
    (b : Stretch j o (date a m) (date a i) (j.s.Q/2)) (l₀ : x-2*(j.s.next.B:ℤ) ≤ o+j.s.B) (u₀ : o ≤ x+2*(j.s.next.B:ℤ)) (k : Bool) :
    ∀ q, date a m ≤ q → q ≤ date (a+r) (m₁+6*highN j.s+2) → heightAt j o (endIx j.s k) q ≤ growAt j.s := by
  have B := wide_body j
  obtain ⟨s1,s2,_,_,_,_,s7,_,_⟩ := S.sizes
  obtain ⟨z1,z2,_,_,_,_,_,z8,_,z10,z11,_⟩ := Z
  rw [date_shift]
  have cC := S.due.clean (z := o) (by linarith [B.1]) (by linarith [B.1])
  have cA := S.due.arms (z := o) (by linarith [B.1]) (by linarith [B.1])
  have cC' : Clean j o a i := by have := cC.part (m := 0) (n := i) (by omega); rwa [Nat.add_zero] at this
  have ec (c : ℕ) : date a (m+c*highN j.s) = date a m+(c:Time)*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
  exact not_soon b cC' (fun b k kQ => site_trunc (cA b k kQ) (by omega)) S.big (r := m+2818*highN j.s)
    (by rw [ec]; norm_num) (by rw [ec]; push_cast; gcongr; norm_num) le_rfl (by omega) (end_on j.s k).1 (by omega)

theorem Wideland.left (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x-(j.s.next.B:ℤ)) false t) {m i : ℕ}
    (b : Stretch j (x-(j.s.next.B:ℤ)) (date a m) (date a i) (j.s.Q/2))
    (flags : ∀ t ∈ Set.Icc (date a m) (date a i), ∀ k < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s (x-(j.s.next.B:ℤ)) k) t →
      (j.cell (j.h (Nineteen.place j.s (x-(j.s.next.B:ℤ)) k) t)).2.core.val.growing true = true)
    (low : F+earlyN j+4000*(j.s.Q*highN j.s) ≤ i) (high : i+7000000001000*(j.s.Q*highN j.s) ≤ E) (up : m+2*highN j.s+lowN j.s.next ≤ i)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t) : False := by
  have B := wide_body j
  obtain ⟨s1,s2,_⟩ := S.sizes
  obtain ⟨o,ho⟩ : ∃ o, o = x-(j.s.next.B:ℤ) := ⟨_,rfl⟩
  have xo : pt j o j.s.Q = x := by unfold pt; rw [← B.2.2,ho]; ring
  have xo' : o+(j.s.Q:ℤ)*j.s.B = x := xo
  rw [← ho] at bids b flags
  have ro := S.room
  have wu : warmup j = 50*highN j.s := rfl
  obtain ⟨r,m₁,N₁,N₂,Z⟩ := S.timing_of low high up
  have early := S.young Z b (by linarith [B.1]) (by linarith [B.1]) true
  obtain ⟨hr,z2,z3,z4,z5,z6,z7,z8,z9,z10,mr,z12⟩ := Z
  have e (n : ℕ) : date (a+r) n = date a (r+n) := date_shift ..
  have lom : lo ≤ date a m := (le_self_add.trans S.D.start).trans (date_le.mpr (Nat.zero_le _))
  have st : date a m+57000000*j.s.high ≤ date a r := by
    refine le_trans (le_of_eq ?_) (date_le.mpr mr)
    rw [date_add]; push_cast; rw [high_cast]
  have Y : Dryzone j x (a+r) N₂ (date a m) := S.D.later (by omega) lom st
  have E₁ : Dryzone j x (a+r) N₁ (date a m) := S.D.later (by omega) lom st
  have gone (z : ℤ) (h : |z-x| < (j.s.next.B:ℤ)) (n : ℕ) (n1 : m₁ ≤ n) (n2 : n ≤ N₂) : bare j z (date (a+r) n) := by
    have a' := abs_lt.mp h
    rw [e]
    exact S.empty z h (r+n) (by omega) (by omega)
  have look (y : ℤ) (q : Time) : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  obtain ⟨c,c1,c2,_,stand⟩ := left_sends S.init S.G (by rw [xo]; linarith [B.1]) (by rw [xo]; linarith [B.1])
    (by
      rw [e,show r+m₁ = T+(r+m₁-T) by omega,date_add]
      refine add_le_add S.from₀ ?_
      exact_mod_cast (show 533*(j.s.Q*highN j.s) ≤ r+m₁-T by omega))
    (by rw [e]; exact S.inside (by omega)) L cell b rfl flags
    (Y.landLeft (z := o) (by linarith) (by linarith [B.1]))
    (le_trans (by gcongr; norm_num) (by rw [e]; exact st : date a m+57000000*j.s.high ≤ date (a+r) 0)) (N₁ := N₁) (by rw [e,← hr]) (by rw [e,← Nat.add_assoc,← hr]; exact date_lt.mpr (Nat.lt_succ_self _))
    (Y.rim (z := o) (by linarith [B.1]) (by linarith [B.1])) S.wide S.K (m₀ := m₁) (by omega) (by omega) (by omega) (by omega)
    early (E₁.far (z := o) (by linarith [B.1]) (by linarith [B.1]))
    (fun n n1 n2 => by rw [xo]; exact gone x (by simpa using (by linarith [B.1] : (0:ℤ) < j.s.next.B)) n n1 (by omega))
    (fun n n1 n2 z' _ h => by rw [xo,← B.2.2] at h; exact gone z' h n n1 (by omega))
    (fun y y1 y2 q q1 q2 _ see => by
      rw [look]
      have k1 : o+2*((j.s.Q:ℤ)*j.s.B) = x+(j.s.Q:ℤ)*j.s.B := by rw [← xo']; ring
      rw [k1] at y1 y2 see
      exact S.beyond (m₀ := r+m₁) (N₁ := i) (o := o) bids (by linarith) (by linarith [B.1]) (by omega) (by omega) (fun n n1 n2 z h => by
        have := gone z h (n-r) (by omega) (by omega)
        rwa [e,show r+(n-r) = n by omega] at this) y1 y2 (by rw [← e]; exact q1) (by rw [hr,← e]; exact q2) see)
    (lo' := lo+2*j.s.high) (fun y yI t t1 t2 => S.D.row (z := pt j o j.s.Q) (by rw [xo]; linarith [B.1]) (by rw [xo]; linarith [B.1]) y yI t
      (le_self_add.trans_lt t1) (t2.trans (by rw [e]; exact date_le.mpr (by omega))))
    (S.back.trans (by rw [e]; exact date_le.mpr (by omega))) le_add_self
    (by
      have := ratio j.s
      have : 402*(j.s.Q*highN j.s) ≤ 403*(j.s.Q*lowN j.s) := by
        have := Nat.mul_le_mul_left j.s.Q this
        linarith
      omega) (S.R4 _ _ _ _) (by omega)
  rw [xo] at stand
  exact un x (by simpa using (by linarith [B.1] : (0:ℤ) < j.s.next.B)) c c1 (c2.trans (by rw [e]; exact S.inside (by omega))) stand

end
end Gacs.Paper.SteadyBirth
