module

public import Cont.Twohits
public import Cont.Gonesoon

/-! **Through a hit.** Dates are absolute numbers here. In each base near x the cells far from the hit keep their age through it, and one
settling strip later each claim is young or near the turn, if this held before (`crossed`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x z y w : ℤ} {A t v lo : Time} {q s u N n B : ℕ}

theorem tail_date (a i : ℕ) : splitEnd j.s (date a i) = date a (i+tailN j) := by
  rw [date_add]
  unfold splitEnd tailN
  push_cast
  rw [high_cast]

/-- A hit of the zone in the dwell from the date i to i+1. -/
def struckAt (j : Stage p d) (x : ℤ) (i : ℕ) : Prop := ∃ t : Time, (i:Time) ≤ t ∧ t < i+1 ∧ hitAt j x t

/-- No hit of the zone from the date u to the date v. -/
def calmOn (j : Stage p d) (x : ℤ) (u v : ℕ) : Prop := ∀ i, u ≤ i → i < v → ¬struckAt j x i

theorem calmOn.no {v : ℕ} (C : calmOn j x u v) (h : inZone j x w) (t1 : (u:Time) ≤ t) (t2 : t < v) : j.h w t ∉ j.L.L.bad := fun b => by
  have f0 := Nat.floor_le (zero_le (a := t))
  have f1 := Nat.lt_floor_add_one t
  exact C ⌊t⌋₊ (Nat.le_floor t1) (by exact_mod_cast f0.trans_lt t2) ⟨t,f0,f1,w,h,b⟩

/-- **The dry zone of a calm time.** -/
theorem calmOn.zone {v : ℕ} (C : calmOn j x u v) (fund : funded j.s) (warm : 6*highN j.s ≤ s) (from₀ : ∀ t : Time, lo < t+3*j.s.high → (u:Time) ≤ t)
    (start : lo+57000000*j.s.high ≤ date s 0) (room : s+N+tailN j+3*highN j.s < v) : Dryzone j x s N lo where
  fund := fund
  warm := warm
  start := start
  dry w w1 w2 t t1 t2 := by
    refine C.no ⟨w1,w2⟩ (from₀ t t1) (lt_of_le_of_lt t2 ?_)
    rw [tail_date,← high_cast]
    unfold date
    exact_mod_cast (show s+(N+tailN j)+3*highN j.s < v by omega)

/-- **Two bad letters of one hit are close in space.** -/
theorem tests2.beside (G : tests2 j x A) (h : inZone j x w) (l : A < t+2*j.s.next.high) (r : t ≤ A+5*j.s.next.high)
    (b : j.h w t ∈ j.L.L.bad) (b' : j.h z v ∈ j.L.L.bad) (n1 : w-z < 4*(j.s.next.B:ℤ)+2*(((j.s.next.B:ℤ)+4)/5))
    (n2 : z-w < 4*(j.s.next.B:ℤ)+2*(((j.s.next.B:ℤ)+4)/5))
    (m1 : t < v+5*j.s.next.high) (m2 : v < t+5*j.s.next.high) : |w-z| < 12*(j.s.B:ℤ) := by
  have D := (Ten.damage_iff j.L.L.bad j.h w t).mpr b
  have D' := (Ten.damage_iff j.L.L.bad j.h z v).mpr b'
  have no := G.pure h l r
  obtain ⟨W,isl,mem⟩ : ∃ W, Ten.Island (Eleven.size j.s.plan.large j.s.n) (Eleven.size j.s.plan.large (j.s.n+1)) (Ten.damage j.L.L.bad j.h) W ∧
      Ten.point w t ∈ W := by
    by_contra! none
    exact no (Ten.lift_boot ⟨D,fun W i m => none W i m⟩)
  have k1 : (t:ℝ) < v+5*j.s.next.high := by exact_mod_cast m1
  have k2 : (v:ℝ) < t+5*j.s.next.high := by exact_mod_cast m2
  have mem' := (Ten.far_iff ..).mp isl.2.2 _ mem _ D' (by
    refine ⟨⟨n1,n2⟩,?_⟩
    change (-(t:ℝ))-(-(v:ℝ)) < 5*(j.s.next.high:ℝ) ∧ (-(v:ℝ))-(-(t:ℝ)) < 5*(j.s.next.high:ℝ)
    constructor <;> linarith)
  have c := Ten.island_span isl mem mem'
  change w-z < 12*(j.s.B:ℤ) ∧ z-w < 12*(j.s.B:ℤ) at c
  rw [abs_lt]
  omega

/-- **The cells of a base far from the hit are clean sites through it.** The hit lies in the 16 dwells after q. -/
theorem scar_place (G : tests2 j x A) (fund : funded j.s) (near : |z-x| ≤ (j.s.next.B:ℤ)) (c1 : calmOn j x u q) {v : ℕ} (c2 : calmOn j x (q+16*highN j.s) v)
    (u1 : u+20*highN j.s ≤ q) (warm : 26*highN j.s ≤ q) (a1 : A < (q:Time)+2*j.s.next.high) (a2 : ((q+16*highN j.s:ℕ):Time) ≤ A+5*j.s.next.high)
    (small : 16*j.s.high < 5*j.s.next.high) (qv : q+86*highN j.s < v) :
    ∃ c : ℤ, ∀ k : ℤ, 0 ≤ k → k < j.s.Q → k < c ∨ c+(44:ℕ) ≤ k → Site j (pt j z k) (q-10*highN j.s) (35*highN j.s+57*highN j.s) := by
  have B := wide_body j
  have H := highN_pos j
  rw [abs_le] at near
  have box {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) {w : ℤ} (m : |w-pt j z k| ≤ 7*(j.s.B:ℤ)) : inZone j x w ∧ z-7*(j.s.B:ℤ) ≤ w ∧ w ≤ z+(j.s.next.B:ℤ)+7*j.s.B := by
    have h1 : k*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right kQ.le B.1.le
    have h0 : 0 ≤ k*(j.s.B:ℤ) := mul_nonneg k0 B.1.le
    rw [← B.2.2] at h1
    rw [abs_le] at m
    unfold pt at m
    unfold inZone
    omega
  -- a bad letter in these dates lies in the hit
  have hit {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) {w : ℤ} (m : |w-pt j z k| ≤ 7*(j.s.B:ℤ)) {t : Time}
      (t1 : date (q-10*highN j.s) 0 < t+9*j.s.high) (t2 : t ≤ date (q-10*highN j.s) (35*highN j.s+57*highN j.s)+3*j.s.high)
      (b : j.h w t ∈ j.L.L.bad) : (q:Time) ≤ t ∧ t < ((q+16*highN j.s:ℕ):Time) := by
    have e1 : ((q-19*highN j.s:ℕ):Time) ≤ t := by
      have : ((q-19*highN j.s:ℕ):Time)+9*j.s.high = date (q-10*highN j.s) 0 := by
        rw [← high_cast]; unfold date; exact_mod_cast (show q-19*highN j.s+9*highN j.s = q-10*highN j.s+0 by omega)
      rw [← this] at t1
      exact (lt_of_add_lt_add_right t1).le
    have e2 : t ≤ ((q+85*highN j.s:ℕ):Time) := by
      refine t2.trans_eq ?_
      rw [← high_cast]; unfold date; exact_mod_cast (show q-10*highN j.s+(35*highN j.s+57*highN j.s)+3*highN j.s = q+85*highN j.s by omega)
    constructor
    · by_contra! h
      exact c1.no (box k0 kQ m).1 (le_trans (by exact_mod_cast (show u ≤ q-19*highN j.s by omega)) e1) h b
    · by_contra! h
      exact c2.no (box k0 kQ m).1 h (e2.trans_lt (by exact_mod_cast (show q+85*highN j.s < v by omega))) b
  have six : 6*highN j.s ≤ q-10*highN j.s := by omega
  by_cases ex : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ ∃ w, |w-pt j z k| ≤ 7*(j.s.B:ℤ) ∧ ∃ t : Time, date (q-10*highN j.s) 0 < t+9*j.s.high ∧
      t ≤ date (q-10*highN j.s) (35*highN j.s+57*highN j.s)+3*j.s.high ∧ j.h w t ∈ j.L.L.bad
  swap
  · push Not at ex
    exact ⟨0,fun k k0 kQ _ => site_of_dry fund six fun w m t t1 t2 => ex k k0 kQ w m t t1 t2⟩
  obtain ⟨k₀,k₀0,k₀Q,w₀,m₀,t₀,s1,s2,b₀⟩ := ex
  have h₀ := hit k₀0 k₀Q m₀ s1 s2 b₀
  have z₀ := box k₀0 k₀Q m₀
  obtain ⟨r,hr⟩ : ∃ r, r = (w₀-z)/(j.s.B:ℤ) := ⟨_,rfl⟩
  have q1 : r*(j.s.B:ℤ) ≤ w₀-z := by rw [hr]; exact Int.ediv_mul_le _ B.1.ne'
  have q2 : w₀-z < (r+1)*(j.s.B:ℤ) := by rw [hr]; exact Int.lt_ediv_add_one_mul_self _ B.1
  refine ⟨r-21,fun k k0 kQ out => site_of_dry fund six fun w m t t1 t2 b => ?_⟩
  have h := hit k0 kQ m t1 t2 b
  have z₁ := box k0 kQ m
  have span : ((q+16*highN j.s:ℕ):Time) = (q:Time)+16*j.s.high := by rw [← high_cast]; push_cast; ring
  have close := G.beside z₁.1 (a1.trans_le (add_le_add_left h.1 _)) (h.2.le.trans a2) b b₀ (by omega) (by omega)
    (by
      refine h.2.trans_le ?_
      rw [span]
      exact add_le_add h₀.1 small.le) (by
      refine h₀.2.trans_le ?_
      rw [span]
      exact add_le_add h.1 small.le)
  rw [abs_lt] at close
  rw [abs_le] at m
  unfold pt at m
  rcases out with f|f
  · have := mul_le_mul_of_nonneg_right (show k+21 ≤ r-1 by omega) B.1.le
    rw [add_mul,sub_mul] at this
    omega
  · have := mul_le_mul_of_nonneg_right (show r+1+21 ≤ k by push_cast at f; omega) B.1.le
    rw [add_mul,add_mul] at this
    rw [add_mul] at q2
    omega

/-- The dates from the hit to the state after it. -/
def mendsN (j : Stage p d) : ℕ := 79*highN j.s+1000000000*(j.s.Q*highN j.s)

/-- **Through a hit.** If the claims of z at the date n before the hit are young or near the turn, they are so after it. -/
theorem crossed (G : tests2 j x A) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q) (fund : funded j.s)
    (near : |z-x| ≤ (j.s.next.B:ℤ)) (c1 : calmOn j x u q) {v : ℕ} (c2 : calmOn j x (q+16*highN j.s) v)
    (a1 : A < (q:Time)+2*j.s.next.high) (a2 : ((q+16*highN j.s:ℕ):Time) ≤ A+5*j.s.next.high)
    (small : 16*j.s.high < 5*j.s.next.high) (qv : q+mendsN j+100*highN j.s+j.s.Q*highN j.s < v)
    (un : u+12*highN j.s ≤ n) (warm : 8*highN j.s ≤ n) (nq : n+30*highN j.s ≤ q) (qn : q ≤ n+tailN j+1000*(j.s.Q*highN j.s))
    (old : 4*(B+24000000000000*j.s.Q) ≤ j.s.U)
    (state : ∀ k, claim j z k (date 0 n) → rowAge j z 0 k n ≤ 8000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z 0 k n+B) :
    nearTurn j z (q+mendsN j) (32000000000000*j.s.Q) (B+24000000000000*j.s.Q) (2*highN j.s) := by
  have Bw := wide_body j
  have H := highN_pos j
  have two := (stages j.s).1
  have QH : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ wide
  have big := (period_size fund K).1
  have re : mendsN j = 79*highN j.s+1000000000*(j.s.Q*highN j.s) := rfl
  have tl : tailN j = 2000000000000*(j.s.Q*highN j.s)+1000000000008*highN j.s := by unfold tailN splitSpan; ring
  have wu : warmup j = 50*highN j.s := rfl
  have near' := abs_le.mp near
  have zone {w : ℤ} (b : box j z w) : inZone j x w := by unfold box at b; unfold inZone; omega
  -- up to the hit
  have P : Clean j z (n-2*highN j.s) (q-9*highN j.s-(n-2*highN j.s)) := clean_of_dry fund (by omega) fun w b t t1 t2 => by
    refine c1.no (zone b) ?_ (lt_of_le_of_lt t2 ?_)
    · have : ((u:ℕ):Time)+9*j.s.high ≤ date (n-2*highN j.s) 0 := by
        rw [← high_cast]; unfold date; exact_mod_cast (show u+9*highN j.s ≤ n-2*highN j.s+0 by omega)
      exact (lt_of_add_lt_add_right (this.trans_lt t1)).le
    · rw [← high_cast]; unfold date
      exact_mod_cast (show n-2*highN j.s+(q-9*highN j.s-(n-2*highN j.s))+3*highN j.s < q by omega)
  have ages {i : ℕ} (iH : i ≤ highN j.s) (k : ℤ) (c : claim j z k (date (q-10*highN j.s) i)) :
      rowAge j z (q-10*highN j.s) k i ≤ 18900000000000*j.s.Q ∨ j.s.U ≤ rowAge j z (q-10*highN j.s) k i+(B+10900000000000*j.s.Q) := by
    obtain ⟨b,hb⟩ : ∃ b, q-10*highN j.s = n-2*highN j.s+b := ⟨q-10*highN j.s-(n-2*highN j.s),by omega⟩
    have e : date (q-10*highN j.s) i = date (n-2*highN j.s) (b+i) := by rw [hb,date_shift]
    have e' : rowAge j z (q-10*highN j.s) k i = rowAge j z (n-2*highN j.s) k (b+i) := by unfold rowAge; rw [e]
    rw [e] at c
    rw [e']
    have lt := age_top j z (n-2*highN j.s) k (b+i)
    obtain ⟨y,hy,ny⟩ := P.loose.age_from (s := 2*highN j.s) le_rfl (b+i) (by omega) (by omega) k c
    have dr : driftN j (2*highN j.s) (b+i) ≤ 10500000000000*j.s.Q := by
      unfold driftN
      have := lag_count j (n := b+i-2*highN j.s) (q := 2010000000000*j.s.Q) (by
        have : 2010000000000*j.s.Q*highN j.s = 2010000000000*(j.s.Q*highN j.s) := by ring
        omega)
      omega
    rcases hy with rfl|⟨k',on',rfl⟩
    · obtain h|h := turn_out (r := 0) (B := 0) (s := driftN j (2*highN j.s) (b+i)) (by omega)
        ((ny.trans (turn_mid (x := 0) (r := 0) (B := 0) (by omega) (.inl le_rfl) (by omega))).mono (by omega)) lt <;> omega
    · have e0 : date (n-2*highN j.s) (2*highN j.s) = date 0 n := by unfold date; congr 1; omega
      have e1 : rowAge j z (n-2*highN j.s) k' (2*highN j.s) = rowAge j z 0 k' n := by unfold rowAge; rw [e0]
      rw [e0] at on'
      have st := state k' on'
      rw [← e1] at st
      have x1 := age_top j z (n-2*highN j.s) k' (2*highN j.s)
      obtain h|h := turn_out (r := 8000000000000*j.s.Q) (B := B) (s := driftN j (2*highN j.s) (b+i)) (by omega)
        ((ny.trans (turn_mid (by omega) st x1)).mono (by omega)) lt <;> omega
  -- through the hit
  obtain ⟨c,st⟩ := scar_place G fund near c1 c2 (by omega) (by omega) a1 a2 small (by omega)
  have C : Clean j z (q-10*highN j.s+35*highN j.s) (2*highN j.s+(warmup j+scarN j)) := clean_of_dry fund (by omega) fun w b t t1 t2 => by
    refine c2.no (zone b) ?_ (lt_of_le_of_lt t2 ?_)
    · have : ((q+16*highN j.s:ℕ):Time)+9*j.s.high ≤ date (q-10*highN j.s+35*highN j.s) 0 := by
        rw [← high_cast]; unfold date; exact_mod_cast (show q+16*highN j.s+9*highN j.s ≤ q-10*highN j.s+35*highN j.s+0 by omega)
      exact (lt_of_add_lt_add_right (this.trans_lt t1)).le
    · rw [← high_cast]; unfold date
      have sc : scarN j = 6*highN j.s+1000000000*(j.s.Q*highN j.s) := by unfold scarN; ring
      exact_mod_cast (show q-10*highN j.s+35*highN j.s+(2*highN j.s+(warmup j+scarN j))+3*highN j.s < v by omega)
  have fin := scar_turn (e := 35*highN j.s) (r := 18900000000000*j.s.Q) (B := B+10900000000000*j.s.Q) K R wide st (fun i iH k c => ages iH k c) (by omega) (by omega) (by omega) C
    (35*highN j.s+2*highN j.s+warmup j+4*highN j.s+1000000000*(j.s.Q*highN j.s)) le_rfl (by unfold scarN; omega)
  intro k c
  have e : date (q+mendsN j) (2*highN j.s) = date (q-10*highN j.s) (35*highN j.s+2*highN j.s+warmup j+4*highN j.s+1000000000*(j.s.Q*highN j.s)) := by
    unfold date; congr 1; omega
  have e' : rowAge j z (q+mendsN j) k (2*highN j.s) = rowAge j z (q-10*highN j.s) k (35*highN j.s+2*highN j.s+warmup j+4*highN j.s+1000000000*(j.s.Q*highN j.s)) := by
    unfold rowAge; rw [e]
  rw [e] at c
  rw [e']
  rcases fin k c with h|h <;> omega

end
end Gacs.Paper.SteadyBirth
