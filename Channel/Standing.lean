module

public import Channel.Stay
public import Channel.Quiet
public import Channel.Out

/-! §20.6 → §21.4. **The row below an upper body which stands for three periods**, as a whole row on a strip of dates. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- No lower damage near the base z for four upper periods before and after s. -/
def sound {p : Design} {d : ℝ} (j : Stage p d) (z : ℤ) (s : Time) : Prop :=
  ∀ w, 10*z-41*(j.s.next.B:ℤ) ≤ 10*w → 10*w < 10*z+51*(j.s.next.B:ℤ) → ∀ r : Time, s ≤ r+4*j.s.next.high →
    r ≤ s+4*j.s.next.high → j.h w r ∉ j.L.L.bad

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {s : Time} {a N : ℕ}

theorem dryzone_of (dry : sound j z s) (a0 : 57000000*highN j.s ≤ a) (a1 : (s:ℝ)+57000010*(highN j.s:ℝ) ≤ a+4*(highN j.s.next:ℝ))
    (top : (a:ℝ)+N ≤ s+3*(highN j.s.next:ℝ)) : Dryzone j z a N ((a-57000000*highN j.s:ℕ):Time) := by
  obtain ⟨s₁,s₂⟩ := short_clear g j
  have M := machine j
  have H := highN_pos j
  have s₁' : (160000000000000000:ℝ)*(highN j.s:ℝ) ≤ ((j.s.Q*highN j.s:ℕ):ℝ) := by exact_mod_cast s₁
  have s₂' : (5000000000000000:ℝ)*((j.s.Q*highN j.s:ℕ):ℝ) ≤ (highN j.s.next:ℝ) := by exact_mod_cast s₂
  have H' : (1:ℝ) ≤ (highN j.s:ℝ) := by exact_mod_cast H
  have ho : ((j.s.high:Time):ℝ) = (highN j.s:ℝ) := by rw [← high_cast]; norm_num
  have hn : ((j.s.next.high:Time):ℝ) = (highN j.s.next:ℝ) := by rw [← high_cast]; norm_num
  obtain ⟨b,hb⟩ : ∃ b, a = b+57000000*highN j.s := ⟨a-57000000*highN j.s,by omega⟩
  have ea : (a:ℝ) = b+57000000*(highN j.s:ℝ) := by rw [hb]; push_cast; ring
  rw [show a-57000000*highN j.s = b by omega]
  refine ⟨M.fund,by omega,?_,fun w w1 w2 r r1 r2 => dry w (by omega) (by omega) r ?_ ?_⟩
  · rw [← high_cast]
    unfold date
    rw [Nat.add_zero,hb]
    push_cast
    exact le_rfl
  · rw [← NNReal.coe_lt_coe] at r1
    rw [← NNReal.coe_le_coe]
    push_cast at r1 ⊢
    rw [ho] at r1
    rw [hn]
    linarith
  · unfold splitEnd splitSpan date at r2
    rw [← NNReal.coe_le_coe] at r2 ⊢
    push_cast at r2 ⊢
    rw [ho] at r2
    rw [hn]
    push_cast at s₁' s₂'
    nlinarith

/-- **The row stands.** The body z is present for three periods from s on. On the strip of dates from a to a+N, which begins after s and ends
a little before the end of the three periods, the row below is whole. -/
theorem standing (dry : sound j z s) (warm : 5*j.s.next.high ≤ s)
    (on : ∀ r, s ≤ r → r ≤ s+3*j.s.next.high+j.s.next.low/8 → j.U.L.present (decoded j.r j.h z r))
    (sa : s ≤ (a:Time)) (top : ((a+N+1500000000000*(j.s.Q*highN j.s):ℕ):Time) ≤ s+3*j.s.next.high) :
    Dryzone j z a N ((a-57000000*highN j.s:ℕ):Time) ∧ Window j z a N ∧ ∀ i, i ≤ N → whole j z a i := by
  obtain ⟨s₁,s₂⟩ := short_clear g j
  obtain ⟨l₁,l₂⟩ := short_look g j
  have M := machine j
  have two := two_le j
  have H := highN_pos j
  have lb := lookback_cast j
  have ⟨v1,v2⟩ := vast M.fund M.R M.K
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  rw [← eX] at s₁ s₂ top lb
  have s₁' : (160000000000000000:ℝ)*(highN j.s:ℝ) ≤ (X:ℝ) := by exact_mod_cast s₁
  have s₂' : (5000000000000000:ℝ)*(X:ℝ) ≤ (highN j.s.next:ℝ) := by exact_mod_cast s₂
  have H' : (1:ℝ) ≤ (highN j.s:ℝ) := by exact_mod_cast H
  have ho : ((j.s.high:Time):ℝ) = (highN j.s:ℝ) := by rw [← high_cast]; norm_num
  have hn : ((j.s.next.high:Time):ℝ) = (highN j.s.next:ℝ) := by rw [← high_cast]; norm_num
  have hl : ((Nineteen.lookback j.s:Time):ℝ) = 2*(X:ℝ) := by rw [lb]; push_cast; ring
  have warm' : 5*(highN j.s.next:ℝ) ≤ s := by rw [← hn]; exact_mod_cast warm
  have sa' : (s:ℝ) ≤ a := by exact_mod_cast sa
  have top' : (a:ℝ)+N+1500000000000*(X:ℝ) ≤ s+3*(highN j.s.next:ℝ) := by rw [← hn]; exact_mod_cast top
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have big (x : ℕ) (h : 5*(highN j.s.next:ℝ)-3*(highN j.s.next:ℝ) ≤ x) : 57000009*highN j.s ≤ x := by
    have : (57000009:ℝ)*(highN j.s:ℝ) ≤ x := by linarith
    exact_mod_cast this
  have D := dryzone_of g (a := a) (N := N) dry (by have := big a (by linarith); omega) (by linarith) (by linarith)
  refine ⟨D,?_⟩
  -- readings at the dates of the three periods
  have quiet (t : Time) (l : s ≤ t) (u : t ≤ s+3*j.s.next.high) : still j z t ∧ lasting j z t := by
    refine ⟨fun w w1 w2 r r1 r2 => dry w w1 w2 r (l.trans r1) ?_,fun r r1 r2 => on r (l.trans r1) ?_⟩
    · refine r2.trans ((add_le_add_left u _).trans_eq ?_)
      ring
    · refine r2.trans (add_le_add u ?_)
      rw [le_div_iff₀ (by norm_num),mul_comm]
      exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans l₂
  obtain ⟨q0,l0⟩ := quiet s le_rfl le_self_add
  obtain ⟨c,e,cap,cs,sc,se,_,_,_,all⟩ := below_from g q0 warm l0
  have cs' : (c:ℝ) ≤ s := by exact_mod_cast cs
  have sc' : (s:ℝ) ≤ c+2*(highN j.s.next:ℝ)+2*(X:ℝ) := by rw [← hn,← hl]; exact_mod_cast sc
  have cb := big c (by linarith)
  obtain ⟨a₀,ha⟩ : ∃ a₀, c = a₀+3*highN j.s := ⟨c-3*highN j.s,by omega⟩
  have ea : (c:ℝ) = a₀+3*(highN j.s:ℝ) := by rw [ha]; push_cast; ring
  have ca : c ≤ a := by exact_mod_cast cs'.trans sa'
  obtain ⟨r₁,hr⟩ : ∃ r₁, a = a₀+r₁ := ⟨a-a₀,by omega⟩
  obtain ⟨N₀,hN⟩ : ∃ N₀, N₀ = r₁+N+1500000000000*X := ⟨_,rfl⟩
  have er : (a₀:ℝ)+N₀ = a+N+1500000000000*(X:ℝ) := by rw [hN,hr]; push_cast; ring
  have D₀ := dryzone_of g (a := a₀) (N := N₀) dry (by omega) (by linarith) (by linarith)
  have dt (i : ℕ) : ((date a₀ i:Time):ℝ) = a₀+i := by unfold date; push_cast; ring
  have wu : warmup j = 50*highN j.s := rfl
  have fa : fallN j ≤ 1450000000000*X := by
    have e1 : endN j = 1346400002000*j.s.Q*highN j.s := rfl
    have e2 : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
    have e3 : 1346400002000*j.s.Q*highN j.s = 1346400002000*X := by rw [eX]; ring
    unfold fallN
    rw [← eX] at e2
    omega
  have up : ∀ i, highN j.s ≤ i → i ≤ N₀ → upright j z (date a₀ i) := by
    intro i i1 i2
    have i1' : (highN j.s:ℝ) ≤ i := by exact_mod_cast i1
    have i2' : (i:ℝ) ≤ N₀ := by exact_mod_cast i2
    rcases Nat.le_total i (3*highN j.s) with x|x
    · have x' : (i:ℝ) ≤ 3*(highN j.s:ℝ) := by exact_mod_cast x
      refine (whole_of_cohort (cap.2.1 _ ?_ ?_).1.cohort).upright
      · rw [← NNReal.coe_le_coe,dt]; push_cast; linarith
      · rw [← NNReal.coe_le_coe]; push_cast; rw [dt,ho]; linarith
    · have x' : 3*(highN j.s:ℝ) ≤ (i:ℝ) := by exact_mod_cast x
      rcases le_total (date a₀ i) s with y|y
      · intro k k0 kQ
        refine all k k0 kQ _ ?_ ?_
        · rw [← NNReal.coe_le_coe,dt]; push_cast; linarith
        · exact y.trans se.le
      · intro k k0 kQ
        have t3 : date a₀ i ≤ s+3*j.s.next.high := by
          rw [← NNReal.coe_le_coe]; push_cast; rw [dt,hn]; linarith
        obtain ⟨q1,l1⟩ := quiet _ y t3
        obtain ⟨_,te,_,_,al⟩ := below g q1 (warm.trans y) l1
        exact al k k0 kQ _ le_rfl te.le
  have B : j.clearBand z ((a₀-57000000*highN j.s:ℕ):Time) (splitEnd j.s (date a₀ N₀)) := by
    have := wide_body j
    exact D₀.band (z := z) (by omega) (by omega)
  have wb := wide_body j
  refine ⟨?_,?_⟩
  · have w := ((D₀.clean (z := z) (by omega) (by omega)).dry (m := r₁) (n := N) (by omega) (by omega)
      (fun i i1 i2 => (up i (by omega) (by omega)).not_hot)).window
    rwa [← hr] at w
  intro i iN
  have w := (D₀.clean (z := z) (by omega) (by omega)).stays_whole g (D₀.arms (z := z) (by omega) (by omega)) M.wide (by omega) B
    (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) D₀.start) (n := r₁+i) (m₀ := highN j.s) up (by omega)
    (r₁+i) (highN j.s) (by omega) (by omega) le_rfl le_rfl (by
      have : date a₀ (highN j.s+2*highN j.s) = (c:Time) := by unfold date; rw [ha]; congr 1; omega
      rw [this]; exact cap.2.1)
  rw [hr,whole_shift]
  exact w

#print axioms standing
end
end Gacs.Paper.SteadyBirth
