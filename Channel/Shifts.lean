module

public import Channel.Flagstretch
public import Channel.Gapright
public import Channel.Casec

/-! §21.4. The later part of a gap, and the ages before a flagged date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {e r z : ℤ} {a N n m m' M q r₀ w₀ : ℕ} {lo : Time} {D : Bool}

theorem Gap.part (G : Gap j e r a N) (rn : r₀+n ≤ N) (fit : Ext.clearN j+warmup j ≤ n) : Gap j e r (a+r₀) n where
  wide := G.wide
  fit := fit
  apart := G.apart
  short := G.short
  clean := fun z l u => (G.clean z l u).part rn
  left := fun i h => by rw [SteadyBirth.date_shift]; exact G.left _ (by omega)
  right := fun i h => by rw [SteadyBirth.date_shift]; exact G.right _ (by omega)

theorem armSites.part (A : armSites j z a N) (rn : r₀+n ≤ N) : armSites j z (a+r₀) n := fun b k kQ =>
  site_trunc (A.shift (r := r₀) (by omega) b k kQ) (by omega)

/-- The age of the end cell as a height. -/
theorem end_height (z : ℤ) (D : Bool) (n : ℕ) : heightAt j z (endIx j.s D) (date a n) = rowAge j z a (endAddr j.s D) n := by
  change rowAge j z a ((endIx j.s D:ℕ):ℤ) n = _
  rw [(end_on j.s D).2.2]

/-- **Before the growth ages.** Between the last young date before a flagged date q and the date M, somewhat before q, the end cell is not
above the start of the growth ages. -/
theorem Upstand.before_flag (S : Upstand j z lo a w₀ N) (h : w₀+2819*highN j.s ≤ m') (late : j.s.Q*(266*highN j.s) ≤ m')
    (y : young j z a m') (last : ∀ i', i' ≤ q → young j z a i' → i' ≤ m') (Mq : M+2000000000000*(j.s.Q*highN j.s) ≤ q) (qN : q ≤ N)
    {t : Time} (l : date a m' ≤ t) (u : t ≤ date a M) : heightAt j z (endIx j.s D) t ≤ growAt j.s := by
  obtain ⟨i,i0,i1,_,eq⟩ := at_date (j := j) l u
  have e : heightAt j z (endIx j.s D) t = heightAt j z (endIx j.s D) (date a i) := by
    unfold heightAt Ballot.ageAt; rw [eq]
  rw [e,end_height]
  by_contra! hi
  have two := two_le j
  have H := highN_pos j
  have L := S.late
  have ⟨v1,v2⟩ := vast S.C.fund S.R S.K
  have gp := grow_place S.C.fund
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have hX : 160000000000000000*highN j.s ≤ X := by rw [eX]; exact Nat.mul_le_mul_right _ S.wide
  rw [← eX] at Mq
  have pm : passM j (14000000000*j.s.Q+j.s.Q) = 1848000001005*X+138*highN j.s := by unfold passM topM; rw [eX]; ring
  have e0 : 0 ≤ endAddr j.s D ∧ endAddr j.s D < j.s.Q := by cases D <;> simp [endAddr] <;> omega
  obtain ⟨i₂,b1,b2,yb⟩ := S.turns (m := i) (M := 14000000000*j.s.Q) (by omega) (by omega) le_rfl (by omega) (by omega) e0.1 e0.2 (by omega)
    (by omega)
  rw [pm] at b2
  have := last i₂ (by omega) yb
  obtain rfl : i = m' := by omega
  have := y.1 _ e0.1 e0.2
  omega

/-- A flagged date is far from the last young date. -/
theorem Upstand.flag_far (S : Upstand j z lo a w₀ N) (h : w₀+2819*highN j.s ≤ m') (y : young j z a m') (m'q : m' ≤ q) (qN : q ≤ N)
    (f : ripeFlag j z a D q) : m'+10000000000000000*(j.s.Q*highN j.s) ≤ q := by
  by_contra! no
  have two := two_le j
  have ⟨v1,v2⟩ := vast S.C.fund S.R S.K
  have gp := grow_place S.C.fund
  have rat := ratio j.s
  have e0 : 0 ≤ endAddr j.s D ∧ endAddr j.s D < j.s.Q := by cases D <;> simp [endAddr] <;> omega
  have XL := Nat.mul_le_mul_left j.s.Q (show 2*highN j.s ≤ 3*lowN j.s by omega)
  have e1 : j.s.Q*(2*highN j.s) = 2*(j.s.Q*highN j.s) := by ring
  have e2 : j.s.Q*(3*lowN j.s) = 3*(j.s.Q*lowN j.s) := by ring
  have e3 : 15000000000000000*j.s.Q*lowN j.s = 5000000000000000*(3*(j.s.Q*lowN j.s)) := by ring
  have := S.after h y (r := 15000000000000000*j.s.Q) (by omega) m'q (by omega) qN e0.1 e0.2
  have := f.1
  omega

end
end Gacs.Paper.SteadyBirth
