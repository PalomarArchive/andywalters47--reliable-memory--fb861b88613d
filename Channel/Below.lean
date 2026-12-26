module

public import Channel.Row
public import Cont.Dryzone
public import Cont.Budget
public import Cont.Machinery

/-! §20.6 → §21.4. While an upper body is present, and for as long as it has a next reading, all its Q pitches hold members.
The only condition is that no lower damage is near for four upper periods before and one after. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {t : Time}

/-- No lower damage near the base z, from four upper periods before t to one after. -/
def still (j : Stage p d) (z : ℤ) (t : Time) : Prop :=
  ∀ w, 10*z-41*(j.s.next.B:ℤ) ≤ 10*w → 10*w < 10*z+51*(j.s.next.B:ℤ) → ∀ r : Time, t ≤ r+4*j.s.next.high →
    r ≤ t+j.s.next.high → j.h w r ∉ j.L.L.bad

/-- The base z is present from t until its next reading can be missed. -/
def lasting (j : Stage p d) (z : ℤ) (t : Time) : Prop :=
  ∀ r, t ≤ r → r ≤ t+(Nineteen.lookback j.s:Time) → j.U.L.present (decoded j.r j.h z r)

theorem lookback_cast (j : Stage p d) : Nineteen.lookback j.s = 2*(j.s.Q*highN j.s) := by
  change 2*j.s.Q*highN j.s = _
  ring

/-- **The readings around t.** The capture c, the last reading v and the next one e. -/
theorem lasting.dates (on : lasting j z t) : ∃ c v e : ℕ, captures j.r j.h z (c:Time) ∧ c ≤ v ∧ (v:Time) ≤ t ∧
    t < (e:Time) ∧ e ≤ v+Nineteen.lookback j.s ∧ (v:Time) ≤ c+2*j.s.next.high ∧
    Nineteen.cohort j.r j.h z (e:Time) ∧
    decoded j.r j.h z t = Nineteen.content j.r.tracks (Nineteen.block j.s j.L j.h z (c:Time)) ∧
    ∀ i : ℕ, c ≤ i → i ≤ e → ∃ w : ℕ, c ≤ w ∧ w ≤ i ∧ i < w+Nineteen.lookback j.s ∧
      Nineteen.cohort j.r j.h z (w:Time) := by
  have pos : 0 < Nineteen.lookback j.s := by
    rw [lookback_cast]
    have := two_le j
    have := highN_pos j
    positivity
  obtain ⟨v,last,⟨c,word,_⟩,read⟩ := Nineteen.actual j.r j.h j.gridline (on t le_rfl le_self_add)
  have read := read.trans (Nineteen.retained_at j.gridline word)
  obtain ⟨v,rfl⟩ := grid_candidate j.r j.h z j.gridline last.2.2.1
  obtain ⟨⟨cap,cv,vc,link⟩,_⟩ := word
  obtain ⟨c,rfl⟩ := grid_candidate j.r j.h z j.gridline cap.1
  obtain ⟨e,le,_,_⟩ := Nineteen.actual j.r j.h j.gridline (on (v+(Nineteen.lookback j.s:Time)) last.2.1.le (add_le_add_left last.1 _))
  obtain ⟨e,rfl⟩ := grid_candidate j.r j.h z j.gridline le.2.2.1
  have ve : v < e := by
    have : ((v+Nineteen.lookback j.s:ℕ):Time) < ((e+Nineteen.lookback j.s:ℕ):Time) := by push_cast; exact le.2.1
    have := Nat.cast_lt.mp this
    omega
  have te : t < (e:Time) := by
    by_contra! c
    exact last.2.2.2 e (Nat.cast_lt.mpr ve) c le.2.2.1
  have ev : e ≤ v+Nineteen.lookback j.s := by
    have : (e:Time) ≤ ((v+Nineteen.lookback j.s:ℕ):Time) := by push_cast; exact le.1
    exact Nat.cast_le.mp this
  refine ⟨c,v,e,cap,Nat.cast_le.mp cv,last.1,te,ev,vc,le.2.2.1.2.2,read,fun i ci ie => ?_⟩
  rcases Nat.le_total i v with iv|vi
  · obtain ⟨w,cw,wi,iw,cand⟩ := link i ⟨Nat.cast_le.mpr ci,Nat.cast_le.mpr iv⟩
    obtain ⟨w,rfl⟩ := grid_candidate j.r j.h z j.gridline cand
    refine ⟨w,Nat.cast_le.mp cw,Nat.cast_le.mp wi,?_,cand.2.2⟩
    have : (i:Time) < ((w+Nineteen.lookback j.s:ℕ):Time) := by push_cast; exact iw
    exact Nat.cast_lt.mp this
  rcases ie.lt_or_eq with ie|rfl
  · exact ⟨v,Nat.cast_le.mp cv,vi,by omega,last.2.2.1.2.2⟩
  · exact ⟨i,by omega,le_rfl,by omega,le.2.2.1.2.2⟩

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {t : Time}

/-- The clearing times are short for an upper period. -/
theorem short_clear (j : Stage (Assembly.receiver.design g) g.val) :
    160000000000000000*highN j.s ≤ j.s.Q*highN j.s ∧ 5000000000000000*(j.s.Q*highN j.s) ≤ highN j.s.next := by
  have M := machine j
  exact ⟨Nat.mul_le_mul_right _ M.wide,le_add_self.trans (budget_sharp M.fund M.K M.R M.wide).2⟩

/-- **Below an upper body all pitches hold members** from its capture until its next reading. -/
theorem below_from (dry : still j z t) (late : 5*j.s.next.high ≤ t) (on : lasting j z t) :
    ∃ c e : ℕ, captures j.r j.h z (c:Time) ∧ (c:Time) ≤ t ∧ t ≤ c+2*j.s.next.high+(Nineteen.lookback j.s:Time) ∧
      t < (e:Time) ∧ (e:Time) ≤ t+(Nineteen.lookback j.s:Time) ∧ Nineteen.cohort j.r j.h z (e:Time) ∧
      decoded j.r j.h z t = Nineteen.content j.r.tracks (Nineteen.block j.s j.L j.h z (c:Time)) ∧
      ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ r, (c:Time) ≤ r → r ≤ (e:Time) → claim j z k r := by
  obtain ⟨c,v,e,cap,cv,vt,te,ev,vc,row,word,reads⟩ := on.dates
  have et : (e:Time) ≤ t+(Nineteen.lookback j.s:Time) := by
    have : (e:Time) ≤ ((v+Nineteen.lookback j.s:ℕ):Time) := Nat.cast_le.mpr ev
    push_cast at this
    exact this.trans (add_le_add_left vt _)
  refine ⟨c,e,cap,(Nat.cast_le.mpr cv).trans vt,?_,te,et,row,word,?_⟩
  · have : (e:Time) ≤ ((v+Nineteen.lookback j.s:ℕ):Time) := Nat.cast_le.mpr ev
    push_cast at this
    exact te.le.trans (this.trans (add_le_add_left vc _))
  obtain ⟨s₁,s₂⟩ := short_clear g j
  have M := machine j
  have two := two_le j
  have H := highN_pos j
  have lb := lookback_cast j
  -- the sizes as reals
  have s₁' : (160000000000000000:ℝ)*(highN j.s:ℝ) ≤ ((j.s.Q*highN j.s:ℕ):ℝ) := by exact_mod_cast s₁
  have s₂' : (5000000000000000:ℝ)*((j.s.Q*highN j.s:ℕ):ℝ) ≤ (highN j.s.next:ℝ) := by exact_mod_cast s₂
  have H' : (1:ℝ) ≤ (highN j.s:ℝ) := by exact_mod_cast H
  have ho : ((j.s.high:Time):ℝ) = (highN j.s:ℝ) := by rw [← high_cast]; norm_num
  have hn : ((j.s.next.high:Time):ℝ) = (highN j.s.next:ℝ) := by rw [← high_cast]; norm_num
  have ev' : (e:ℝ) ≤ v+2*((j.s.Q*highN j.s:ℕ):ℝ) := by rw [lb] at ev; exact_mod_cast ev
  have te' : (t:ℝ) < e := by exact_mod_cast te
  have vt' : (v:ℝ) ≤ t := by exact_mod_cast vt
  have vc' : (v:ℝ) ≤ c+2*(highN j.s.next:ℝ) := by
    rw [← hn]; exact_mod_cast vc
  have late' : 5*(highN j.s.next:ℝ) ≤ t := by rw [← hn]; exact_mod_cast late
  have ce : c < e := by
    have : (c:ℝ) < e := lt_of_le_of_lt (by exact_mod_cast (Nat.cast_le (α := ℝ)).mpr cv) (vt'.trans_lt te')
    exact_mod_cast this
  have big : 57000009*highN j.s ≤ c := by
    have : (57000009:ℝ)*(highN j.s:ℝ) ≤ c := by linarith
    exact_mod_cast this
  obtain ⟨a,ha⟩ : ∃ a, c = a+3*highN j.s := ⟨c-3*highN j.s,by omega⟩
  obtain ⟨N,hN⟩ : ∃ N, e = a+N := ⟨e-a,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, a = b+57000000*highN j.s := ⟨a-57000000*highN j.s,by omega⟩
  have dc : date a (highN j.s+2*highN j.s) = (c:Time) := by unfold date; rw [ha]; congr 1; omega
  have de : date a N = (e:Time) := by unfold date; rw [hN]
  have ea : (c:ℝ) = b+57000003*(highN j.s:ℝ) := by rw [ha,hb]; push_cast; ring
  have D : Dryzone j z a N (b:Time) := by
    refine ⟨M.fund,by omega,?_,fun w w1 w2 r r1 r2 => dry w
      (by have b : (0:ℤ) ≤ j.s.next.B := Int.natCast_nonneg _
          omega) (by have b : (0:ℤ) ≤ j.s.next.B := Int.natCast_nonneg _
                     omega) r ?_ ?_⟩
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
    · rw [de] at r2
      unfold splitEnd splitSpan at r2
      rw [← NNReal.coe_le_coe] at r2 ⊢
      push_cast at r2 ⊢
      rw [ho] at r2
      rw [hn]
      push_cast at s₁' s₂' ev'
      nlinarith
  have C : Clean j z a N := D.clean (by omega) (by omega)
  have A : armSites j z a N := D.arms (by omega) (by omega)
  have B := D.band (z := z) (by omega) (by omega)
  have l : (b:Time)+56000001*j.s.high ≤ date a 0 := le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) D.start
  have wh (w : ℕ) (cw : c ≤ w) (co : Nineteen.cohort j.r j.h z (w:Time)) : whole j z a (w-a) :=
    whole_of_cohort (by unfold date; rwa [show a+(w-a) = w by omega])
  have core := fun n mn ne k k0 kQ => C.row g A B l (m := highN j.s) (e := N) (n := n) le_rfl (by rw [dc]; exact cap.2.1) le_rfl
    (fun i x y => by
      obtain ⟨w,cw,wi,iw,co⟩ := reads (a+i) (by omega) (by omega)
      exact ⟨w-a,by omega,by omega,by rw [lb] at iw; omega,wh w cw co⟩)
    (by have := wh e ce.le row; rwa [show e-a = N by omega] at this) mn ne (k := k) k0 kQ
  intro k k0 kQ r tr re
  have ir : ⌊r⌋₊ ≤ e := by have := Nat.floor_mono re; rwa [Nat.floor_natCast] at this
  have ci : c ≤ ⌊r⌋₊ := Nat.le_floor tr
  suffices h : claim j z k (date a (⌊r⌋₊-a)) by
    unfold date at h
    rw [show a+(⌊r⌋₊-a) = ⌊r⌋₊ by omega] at h
    unfold claim member at h ⊢
    have same := floor_state (j := j) (pt j z k) r
    unfold Stage.markAt at h ⊢
    rw [same]
    exact h
  rcases ci.eq_or_lt with eq|lt
  · rw [← eq]
    exact (wh c le_rfl cap.2.1.now.1.cohort).claims k0 kQ
  · exact core (⌊r⌋₊-a) (by omega) (by omega) k k0 kQ _ le_rfl (by omega)

/-- **Below an upper body all pitches hold members until its next reading.** -/
theorem below (dry : still j z t) (late : 5*j.s.next.high ≤ t) (on : lasting j z t) :
    ∃ e : ℕ, t < (e:Time) ∧ (e:Time) ≤ t+(Nineteen.lookback j.s:Time) ∧ Nineteen.cohort j.r j.h z (e:Time) ∧
      ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ r, t ≤ r → r ≤ (e:Time) → claim j z k r := by
  obtain ⟨c,e,_,ct,_,te,et,row,_,all⟩ := below_from g dry late on
  exact ⟨e,te,et,row,fun k k0 kQ r l u => all k k0 kQ r (ct.trans l) u⟩

#print axioms below

end
end Gacs.Paper.SteadyBirth
