module

public import Gacs.Paper.Time19.LaterTick

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

variable {g : Goal} {j : Stage (installed g) g.val} {i : ℕ} {k y : Time}
    (b : Stretch j o lo hi pivot)
include b

theorem firstPulse (anchor : Caught j o lo hi i) (early : lo ≤ t) (before : t < i) :
    level j o t < pulse j.s := by
  have paid := pulsePaid j
  obtain ⟨q,_,read,old⟩ := anchor.pre
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have h := priorHeight b on anchor.ends read (old.symm ▸ paid.1) early before
  rw [atRoot,atRoot] at h
  rw [atRoot] at old
  omega

theorem reload : ∃ i k t y, Later j o lo hi i k t y := by
  have paid := pulsePaid j
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  obtain ⟨i,rise⟩ := b.locate on paid.1 (by omega)
  have stamp := rise.jump
  rw [zeroPoint] at stamp
  have warm : lo+2818*j.s.high < (i:Time) :=
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
      rise.warm
  have here : level j o i = pulse j.s := by
    have age := rise.post
    rw [atRoot] at age
    omega
  have count : left j o i = 132 := by
    obtain ⟨w,q,h⟩ := beat b warm rise.ends stamp
    have early : lo ≤ w := le_of_add_le_add_right ((show lo+j.s.high ≤ lo+2818*j.s.high by
      exact add_le_add_right (le_mul_of_one_le_left' (by norm_num)) _).trans
        (warm.le.trans h.high))
    exact h.reload ((firstPulse b rise early h.next.1).trans_eq here.symm)
  obtain ⟨z,stop⟩ := b.locate on (k:=pulse j.s) (by omega) paid.2.2.le
  have last := stop.jump
  rw [zeroPoint] at last
  have done := stop.post
  rw [atRoot] at done
  have first : (i:Time) < z := by
    rcases lt_trichotomy (i:Time) (z:Time) with d|d|d
    · exact d
    · rw [d] at here
      omega
    have early := firstPulse b rise (le_self_add.trans stop.warm.le) d
    omega
  obtain ⟨k,step,limit⟩ := afterward first last
  obtain ⟨lk,ck⟩ := drops b warm stamp step (limit.trans stop.ends) (by omega)
  have kz := lt_of_le_of_ne limit (by intro eq;rw [eq] at lk;omega)
  obtain ⟨t,middle,cap⟩ := afterward kz last
  obtain ⟨lt,ct⟩ := drops b (warm.trans step.1) step.2.1 middle (cap.trans stop.ends) (by omega)
  have tz := lt_of_le_of_ne cap (by intro eq;rw [eq] at lt;omega)
  obtain ⟨y,read,yz⟩ := afterward tz last
  exact ⟨i,k,t,y,rise,step,middle,read,yz.trans stop.ends,here,count,
    ⟨lk.trans here,by omega⟩,⟨lt.trans (lk.trans here),by omega⟩⟩

omit b in
theorem hasReload : Reload := fun _ _ _ _ _ _ b => reload b
end
end Gacs.Paper.Frontier.Time19
