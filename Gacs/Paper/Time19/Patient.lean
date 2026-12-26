module

public import Gacs.Paper.Time19.WaitGoal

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

theorem patientDated : Dated patient :=
  fun _ _ _ _ _ w _ => stopsDated _ _ _ _ w

theorem patientCausal : Causal patient :=
  fun _ _ _ _ _ w _ _ _ => stopsCausal _ _ _ _ w

theorem patientEntry : PatientEntry := ⟨patientDated,patientCausal⟩

variable {g : Goal} {j : Stage (installed g) g.val} {e : j.Task} {i : ℕ}
variable (tr : Trail g e lo hi)
include tr

theorem Trail.stretch : Stretch j e.x lo hi (j.s.Q/2) := by
  rcases tr with ⟨rfl,_,p⟩|⟨rfl,_,p⟩
  · exact p.strip
  exact openEnough g j e hi p

theorem Trail.short : e.u ≤ lo+2*j.s.high := by
  rcases tr with ⟨rfl,_,p⟩|⟨rfl,_,p⟩
  · rw [seedAt,leadIn,add_assoc,show j.s.high+2*j.s.high = 3*j.s.high by ring]
    exact le_tsub_add
  exact le_self_add.trans le_self_add

theorem Trail.until : hi ≤ e.v := by
  rcases tr with ⟨rfl,_,p⟩|⟨rfl,_,p⟩
  · exact p.last
  exact p.stop

theorem Trail.start {k : ℕ} (awake : e.u ≤ k)
    (settled : settle (installed g).plan j.n e.a (k+delay (installed g).plan j.n)) :
    lo ≤ k := by
  rcases tr with ⟨rfl,_,p⟩|⟨rfl,hit,p⟩
  · exact p.date.1.trans awake
  obtain ⟨u,hu,early,_⟩ := hit
  change e.a+62000000*j.s.high ≤ (k+delay (installed g).plan j.n:ℕ) at settled
  rw [Nat.cast_add] at settled
  have gap : afterStorm e + (delay (installed g).plan j.n:Time) ≤
      e.a+62000000*j.s.high := by
    have lim : (delay (installed g).plan j.n:Time) ≤ 6*j.s.high := delaySmall _ _
    unfold afterStorm
    have earl := hu.le.trans early
    refine (add_le_add (add_le_add_left earl _) lim).trans ?_
    rw [show e.a+6*j.s.high+61000000*j.s.high+6*j.s.high =
        e.a+61000012*j.s.high by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact le_of_add_le_add_right (gap.trans settled)

theorem Trail.earned (s : SignalAt g e lo i) :
    settle (installed g).plan j.n e.a (i+delay (installed g).plan j.n) := by
  have b := tr.stretch
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have W := spare j.s b.room
  have budget : lo+62000002*j.s.high ≤ hi := by
    have leadTime : lo+(lead j.s:Time)*j.s.high ≤ hi := by
      rcases tr with ⟨rfl,_,p⟩|⟨rfl,_,p⟩
      · exact p.paid
      exact p.paid
    have enough : 62000002 ≤ lead j.s := by unfold lead;omega
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast enough) zero_le) _).trans
      leadTime
  have waited : lo+62000002*j.s.high ≤ i := by
    by_contra! early
    have drift := b.drift (k:=62000002) on le_rfl s.lower (early.le.trans budget)
      (by rw [Nat.cast_ofNat];exact early.le)
    have tiny := b.small on
    rw [atRoot,atRoot] at drift
    rw [atRoot] at tiny
    have paid := pulsePaid j
    have large := WorkBand.compute j.s b.room
    have ht : level j e.x i = pulse j.s := s.on.2.2.1
    omega
  have start := (Twenty.first j.r j.h e.event).1.trans tr.short
  change e.a+62000000*j.s.high ≤ _
  apply (add_le_add_left start (62000000*j.s.high)).trans
  rw [show lo+2*j.s.high+62000000*j.s.high = lo+62000002*j.s.high by ring]
  exact waited.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

end
end Gacs.Paper.Frontier.Time19
