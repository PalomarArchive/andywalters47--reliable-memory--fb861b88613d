module

public import Gacs.Paper.S17.PatchObservation

/-! §16.4. Select one full cone of actually tested pitches clear of the physical island. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- Two failed tests sixteen or more widths apart after their
margins would require distinct damage islands in one charged area. -/
theorem separated_tests {k' : ℕ} (left : k < j.s.Q) (right : k' < j.s.Q)
    (apart : k+30 ≤ k') (start : e.u ≤ a+2*j.s.high) (stop : a ≤ e.v)
    (start' : e.u ≤ b+2*j.s.high) (stop' : b ≤ e.v)
    (bad : ¬guard j.M j.h (Nineteen.place j.s e.y k) a true) :
    guard j.M j.h (Nineteen.place j.s e.y k') b true := by
  refine e.pitch_test right start' stop' ?_
  intro z w hit near _ _
  refine bad (e.pitch_test left start stop ?_)
  intro y t second within _ _
  have short : |y-z| < 4*(j.s.next.B:ℤ) := by
    have l := Ten.in_I.mp second.1
    have r := Ten.in_I.mp hit.1
    simp only [Bool.false_eq_true,ite_false] at l r
    rw [abs_lt]
    omega
  have close := (grouped j.r j.h e.guarded second hit short).1
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have h : (k:ℤ)+30 ≤ k' := by exact_mod_cast apart
  have w := mul_le_mul_of_nonneg_right h pos.le
  rw [add_mul] at w
  unfold Nineteen.place at near within
  rw [abs_le] at near within
  change |y-z| < 12*(j.s.B:ℤ) at close
  rw [abs_lt] at close
  omega

/-- One fixed choice works on the entire charged interval.
Every pitch of the full cone is tested, not just the surviving
middle line. The choice can depend on where the island lies. -/
theorem select_patch (room : 400000000 ≤ j.s.plan.R) (start : e.u ≤ a+2*j.s.high) :
    ∃ i, Core j.s i ∧ j.cleanStrip e.y i 1000000000 a e.v := by
  have sz := patch_size (s:=j.s) room
  let i := j.s.Q/2-2000000000
  let l := j.s.Q/2+2000000000
  have left : Core j.s i := ⟨sz,by unfold i;omega,by unfold i;omega⟩
  have right : Core j.s l := ⟨sz,le_rfl,by unfold l;omega⟩
  by_cases good : j.cleanStrip e.y i 1000000000 a e.v
  · exact ⟨i,left,good⟩
  unfold cleanStrip at good
  push Not at good
  obtain ⟨k,h,t,ht,bad⟩ := good
  refine ⟨l,right,?_⟩
  intro k' h' b hb
  have gap : k+30 ≤ k' := by unfold around at h h'; unfold i at h; unfold l at h'; omega
  exact e.separated_tests (Nat.lt_of_succ_lt (around.inner left.space h).2)
    (Nat.lt_of_succ_lt (around.inner right.space h').2) gap
    (start.trans (add_le_add_left ht.1 _)) ht.2 (start.trans (add_le_add_left hb.1 _)) hb.2 bad

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
