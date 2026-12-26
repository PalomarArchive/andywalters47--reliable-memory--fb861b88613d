module

public import Gacs.Paper.Frontier.HueFence
public import Gacs.Paper.Frontier.HueRoom
public import Gacs.Paper.Frontier.HueBudget

/-! §21.12. The border from one local statement. A work period has far fewer than Q colony sweeps, so an end cell may lose
2^300 widths in every sweep of Q upper dwells and the padding of a quarter body is still not used up. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)
variable {g : Goal} (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val)

/-- Two cells of the message color stand at a and b at t, and nothing else was ever seen between them. -/
def Held (a b : ℤ) (t : Time) : Prop :=
  ((lower R).present a t ∧ (lower R).hue ((lower R).h a t) = R.m.msg 0) ∧
  ((lower R).present b t ∧ (lower R).hue ((lower R).h b t) = R.m.msg 0) ∧ Pure R a b t

/-- The local statement that remains. In one sweep of Q upper dwells each end gives up at most K widths. -/
def SweepAt (K : ℕ) : Prop :=
  ∀ l h : ℤ, l ≤ h → h-l ≤ 7*Lift21.span (Assembly.receiver.design g).plan R.n →
    3*(h-l) < ((lower R).s.next.B:ℤ) → StartStrip R l h →
    ∀ Y : ℤ, 246*((lower R).s.next.B:ℤ) ≤ Y → Y ≤ 5340*((lower R).s.next.B:ℤ) →
    ∀ u : Time, byStart R u → (∀ y, |y-R.x| ≤ Y → ∀ v ≤ u, ¬Wrong R y v) →
    ∀ (a b : ℤ) (t t' : Time), (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time) ≤ t → t ≤ t' →
      t' ≤ t+((lower R).s.Q:Time)*(lower R).s.high → t' ≤ u →
      |a-R.x| ≤ Y → |b-R.x| ≤ Y → (b+((lower R).s.B:ℤ) ≤ l ∨ h ≤ a) →
      ((lower R).s.next.B:ℤ) ≤ 8*(b-a) → Held R a b t →
      ∃ a' b', a ≤ a' ∧ a' ≤ a+(K:ℤ)*(lower R).s.B ∧ b-(K:ℤ)*(lower R).s.B ≤ b' ∧ b' ≤ b ∧ Held R a' b' t'

set_option exponentiation.threshold 6000

theorem wideQ : let f := (Assembly.receiver.design g).plan
    0 < Eleven.Q f.R R.n ∧ 2^400 ≤ Eleven.Q f.R R.n := by
  intro f
  have q0 : 0 < Eleven.Q f.R R.n := by
    have r := f.large
    exact Nat.pow_pos (by omega)
  refine ⟨q0,Nat.le_of_mul_le_mul_right (c:=Eleven.Q f.R R.n) ?_ q0⟩
  refine (Nat.mul_le_mul_left _ ?_).trans (receiver_room g R.n)
  have o := overrun f R.n
  have p : 0 < Eleven.P f.R R.n := by have := (base_factors f.large R.n).2; omega
  have r : 0 < f.R := by have := f.large; omega
  calc
    _ ≤ f.R*Eleven.Q f.R R.n := Nat.le_mul_of_pos_left _ r
    _ ≤ f.R*Eleven.Q f.R R.n*Eleven.P f.R R.n := Nat.le_mul_of_pos_right _ p
    _ ≤ _ := o.le

/-- The number of sweeps up to `start (n+1)`, times 2^304, is at most Q. -/
theorem sweeps : ∃ M : ℕ, 2^304*M ≤ (lower R).s.Q ∧
    ∀ u, byStart R u → u ≤ (M:Time)*(((lower R).s.Q:Time)*(lower R).s.high) := by
  let s := (lower R).s
  let V := Eleven.U (Assembly.receiver.design g).plan.R R.n
  have room : 2^400*V ≤ s.Q*s.Q := receiver_room g R.n
  obtain ⟨q0,wide⟩ := wideQ R
  change 0 < s.Q at q0
  change 2^400 ≤ s.Q at wide
  refine ⟨3001*V/s.Q+1,?_,?_⟩
  · change 2^304*(3001*V/s.Q+1) ≤ s.Q
    have div : s.Q*(3001*V/s.Q) ≤ 3001*V := Nat.mul_div_le _ _
    have first : 2*(2^304*(3001*V/s.Q)) ≤ s.Q := by
      refine Nat.le_of_mul_le_mul_left (c:=s.Q) ?_ q0
      calc
        _ = 2^305*(s.Q*(3001*V/s.Q)) := by ring
        _ ≤ 2^305*(3001*V) := Nat.mul_le_mul_left _ div
        _ = (2^305*3001)*V := by ring
        _ ≤ 2^400*V := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ _ := room
    have second : 2*2^304 ≤ s.Q := le_trans (by norm_num) wide
    omega
  intro u date
  have cap := FirstHue.cap (Assembly.receiver.design g).plan R.n
  have low : (Eleven.lower (Assembly.receiver.design g).plan.R (R.n+1):Time) ≤ (V:Time)*s.high := by
    have f := (large_factors (Assembly.receiver.design g).plan.large R.n).2.1
    have p := (Eleven.step (Assembly.receiver.design g).plan.large R.n)
    have h : s.low ≤ s.high := (limits s).2.2.2.1
    rw [Eleven.lower,Nat.cast_mul,mul_comm]
    exact mul_le_mul (Nat.cast_le.mpr f) h zero_le zero_le
  have count : 3001*V ≤ (3001*V/s.Q+1)*s.Q := by
    have := Nat.lt_div_mul_add (a:=3001*V) q0
    rw [add_mul,one_mul]; exact this.le
  calc
    u ≤ _ := date
    _ ≤ ((3000+1:ℕ):Time)*((V:Time)*s.high) := cap.le.trans (mul_le_mul_of_nonneg_left low zero_le)
    _ = ((3001*V:ℕ):Time)*s.high := by push_cast; ring
    _ ≤ (((3001*V/s.Q+1)*s.Q:ℕ):Time)*s.high := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) zero_le
    _ = _ := by push_cast; ring

variable {R}

theorem border_of_sweep (big : 2*SelfOrg.cost ≤ (Assembly.receiver.design g).plan.R)
    (init : (lower R).startBirth) (sweep : SweepAt R (2^300)) : Border R := by
  obtain ⟨pos,wide,ratio,_,_⟩ := metric R
  obtain ⟨M,few,enough⟩ := sweeps R
  let b₀ := ((lower R).s.B:ℤ)
  let N := ((lower R).s.next.B:ℤ)
  let P := N/4
  change 0 < b₀ at pos
  change 23*b₀ ≤ N at wide
  change ((lower R).s.Q:ℤ)*b₀ = N at ratio
  have loss : 16*((M:ℤ)*((2^300:ℕ):ℤ)*b₀) ≤ N := by
    have few' : 16*((M:ℤ)*((2^300:ℕ):ℤ)) ≤ ((lower R).s.Q:ℤ) := by
      have : 16*(M*2^300) ≤ (lower R).s.Q := by omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right few' pos.le
    rw [ratio] at this
    linarith
  have huge : 2^300*b₀ ≤ N := by
    have q : 2^400 ≤ (lower R).s.Q := (wideQ R).2
    have q' : (2:ℤ)^300 ≤ ((lower R).s.Q:ℤ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide) (by decide : 300 ≤ 400)).trans q
    rw [←ratio]
    exact mul_le_mul_of_nonneg_right q' pos.le
  have roomy : 1000*b₀ ≤ N := by
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) pos.le) huge
  refine ⟨P,?_,?_,?_⟩
  · change b₀ ≤ N/4
    omega
  · change 4*(N/4) ≤ N
    omega
  intro l h le width small strip Y low top u after date clear z near off on
  change 3*(h-l) < N at small
  change 246*N ≤ Y at low
  change Y ≤ 5340*N at top
  change |z-R.x|+N/4 ≤ Y at near
  change z+N/4 ≤ l ∨ h+N/4 ≤ z at off
  have k := abs_le.mp (le_refl |z-R.x|)
  let T := (SelfOrg.start (Assembly.receiver.design g).plan R.n:Time)
  change T < u at after
  have edge (y : ℤ) (lo : z-N/4+b₀ ≤ y) (hi : y ≤ z+N/4-b₀) :
      |y-R.x| ≤ 5370*Lift21.big (Assembly.receiver.design g).plan R.n ∧
        (y+(B (Assembly.receiver.design g).plan.R R.n:ℤ) ≤ l ∨ h ≤ y) := by
    constructor
    · change |y-R.x| ≤ 5370*N
      rw [abs_le]; omega
    change y+b₀ ≤ l ∨ h ≤ y
    omega
  have find (y : ℤ) (lo : z-N/4+4*b₀ ≤ y) (hi : y ≤ z+N/4-4*b₀) :
      ∃ x, |x-y| < 3*b₀ ∧ (lower R).present x T := by
    obtain ⟨n,f⟩ := edge y (by omega) (by omega)
    exact coveredWide R init strip n f le_rfl (after.le.trans date)
  have old (y : ℤ) (lo : z-N/4+b₀ ≤ y) (hi : y ≤ z+N/4-b₀) (v : Time) (vt : v ≤ T)
      (live : (lower R).present y v) : (lower R).hue ((lower R).h y v) = R.m.msg 0 := by
    obtain ⟨n,f⟩ := edge y lo hi
    exact pastFar R big init strip y n v vt live f
  obtain ⟨a₀,ca,ona⟩ := find (z-N/4+4*b₀) le_rfl (by omega)
  obtain ⟨c₀,cc,onc⟩ := find (z+N/4-4*b₀) (by omega) le_rfl
  rw [abs_lt] at ca cc
  let D := ((lower R).s.Q:Time)*(lower R).s.high
  let e := ((2^300:ℕ):ℤ)*b₀
  have e0 : 0 ≤ e := by positivity
  have run : ∀ m ≤ M, ∃ a c, a₀ ≤ a ∧ a ≤ a₀+(m:ℤ)*e ∧ c₀-(m:ℤ)*e ≤ c ∧ c ≤ c₀ ∧
      Held R a c (min (T+(m:Time)*D) u) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨a₀,c₀,le_rfl,by simp,by simp,le_rfl,?_⟩
      have eq : min (T+((0:ℕ):Time)*D) u = T := by simp [after.le]
      rw [eq]
      exact ⟨⟨ona,old a₀ (by omega) (by omega) T le_rfl ona⟩,⟨onc,old c₀ (by omega) (by omega) T le_rfl onc⟩,
        fun y site v vt live => old y (by have := site.1; omega) (by have := site.2; omega) v vt live⟩
    | succ m ih =>
      intro few'
      obtain ⟨a,c,al,ah,cl,ch,held⟩ := ih (by omega)
      have part : (m:ℤ)*e ≤ (M:ℤ)*e := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ M)) e0
      have whole : 16*((M:ℤ)*e) ≤ N := by
        have : (M:ℤ)*e = (M:ℤ)*((2^300:ℕ):ℤ)*b₀ := by unfold e; ring
        rw [this]; exact loss
      generalize (M:ℤ)*e = X at part whole
      generalize hx : (m:ℤ)*e = x at *
      have step : ((m+1:ℕ):Time)*D = (m:Time)*D+D := by push_cast; ring
      obtain ⟨a',c',h1,h2,h3,h4,held'⟩ := sweep l h le width small strip Y low top u date clear a c
        (min (T+(m:Time)*D) u) (min (T+((m+1:ℕ):Time)*D) u) (le_min le_self_add after.le)
        (min_le_min_right _ (by rw [step,←add_assoc];exact le_self_add))
        (by
          change _ ≤ min (T+(m:Time)*D) u+D
          rw [step,←add_assoc]
          rcases le_total (T+(m:Time)*D) u with q|q
          · rw [min_eq_left q]; exact min_le_left _ _
          · rw [min_eq_right q]; exact (min_le_right _ _).trans le_self_add)
        (min_le_right _ _) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
        (by change c+b₀ ≤ l ∨ h ≤ a; omega) (by change N ≤ 8*(c-a); omega) held
      change a' ≤ a+e at h2
      change c-e ≤ c' at h3
      have next : ((m+1:ℕ):ℤ)*e = x+e := by rw [←hx]; push_cast; ring
      exact ⟨a',c',by omega,by rw [next];omega,by rw [next];omega,by omega,held'⟩
  obtain ⟨a,c,al,ah,cl,ch,held⟩ := run M le_rfl
  have whole : 16*((M:ℤ)*e) ≤ N := by
    have : (M:ℤ)*e = (M:ℤ)*((2^300:ℕ):ℤ)*b₀ := by unfold e; ring
    rw [this]; exact loss
  have last : min (T+(M:Time)*D) u = u := min_eq_right ((enough u date).trans le_add_self)
  rw [last] at held
  generalize (M:ℤ)*e = X at *
  exact held.2.2 z ⟨by omega,by omega⟩ u le_rfl on

#print axioms border_of_sweep
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
