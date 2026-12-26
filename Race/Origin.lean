module

public import Race.Speak

/-! §21.11. Each cell which bids stands for a run of its home, whether the home is whole at that date or not. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r : Bool} {a b t u v w T : Time}

theorem someArm (i : Address e.j.s) : ∃ r, onArm r i := by
  unfold onArm
  rcases le_total (center e.j.s) i.val with h|h
  · exact ⟨true,by simpa using h⟩
  · exact ⟨false,by simpa using h⟩

/-- §21.11, the origin of a bid. -/
theorem origin (seed : Seeded) (home : housed e c) (cap : t + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (on : here e c k t)
    (b : Bids e.j.s.plan.R (face e c k t) (dist e.j k)) : ∃ j : Run e, Speaks j c k t := by
  have capT : t ≤ e.stop := le_self_add.trans cap
  have large : 400000000 ≤ e.j.s.plan.R := huge g
  have far := b.far
  have late := b.late
  have wideX : 400000000*(face e c k t).size ≤ e.j.s.plan.R*(face e c k t).size := Nat.mul_le_mul_right _ large
  obtain ⟨r,arm⟩ := someArm k
  obtain ⟨q,z,line,last,zk⟩ := trail seed home arm capT on
  obtain ⟨x0,_,xa⟩ := line.span (Nat.zero_le _) le_rfl
  rw [last] at x0
  rw [last,zk,Nat.sub_zero] at xa
  change (face e c k t).age ≤ _ at xa
  have mid : (z 0).val = center e.j.s := by
    have := line.far 0 (Nat.zero_le _)
    unfold dist at this; omega
  have on0 := line.on 0 (Nat.zero_le _)
  have cap0 := x0.trans capT
  obtain ⟨B,born,gap,core⟩ := bornAt seed home mid cap0 on0 (by omega) ((add_le_add_left x0 _).trans cap)
  have lo : (↑(B+1):Time) ≤ q 0 := by
    refine le_trans ?_ gap
    push_cast
    refine add_le_add_right ?_ _
    have H := high_one e
    rify at H ⊢; linarith
  let L : Life e := ⟨c,z 0,B,born,home,fun pos => born.clean seed home pos⟩
  by_cases ok : L.sound t
  · refine L.speaks seed (lo.trans x0) capT ok on ?_ b
    have lng := L.long seed lo cap0 on0 (by change 68 ≤ ageAt e c (z 0) (q 0); omega)
    change (B:Time) + (65*ageAt e c (z 0) (q 0):ℕ)*e.j.s.high ≤ q 0 at lng
    refine le_trans (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _) lng) x0
    exact_mod_cast (by omega : 4096*dist e.j k ≤ 65*ageAt e c (z 0) (q 0))
  · exact L.speaksLost seed capT ok b line last zk lo core

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.origin
