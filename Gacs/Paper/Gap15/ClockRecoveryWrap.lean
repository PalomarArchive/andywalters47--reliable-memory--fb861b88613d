module

public import Gacs.Paper.Gap15.ClockRecoveryVote

/-! G · §17.2 → §20.2. A member column which ends inside the voting band cannot have reached the last age within its short interruption. Count calls in both directions around the cyclic cut. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



open Ballot

theorem cannot_wrap (r : MemberRun j.A x b a)
    (span : a ≤ b+61000000*j.s.high)
    (lower : 122000002 < ageAt j x a)
    (upper : ageAt j x a + 122000004 < j.s.U) :
    ageAt j x b + 2 < j.s.U := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have cap := j.grid_span (n:=61000000) r g (by rw [Nat.cast_ofNat];exact span)
  let age (i : ℕ) := (j.A.F (j.h x (g.date i))).age
  by_contra! bad
  have outer (i : ℕ) (l : i ≤ g.n) : (age i).val ≤ i ∨ j.s.U ≤ (age i).val+i+2 := by
    induction i with
    | zero =>
      right
      rw [Nat.add_zero]
      change j.s.U ≤ (j.A.F (j.h x (g.date 0))).age.val + 2
      rw [g.first]
      change j.s.U ≤ ageAt j x b + 2
      omega
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step r g l
      have hi := ordinary_upper (s:=j.s) m
      have lo := ordinary_upper (s:=j.s) (reverse_amount m)
      unfold reverseCut at hi lo
      omega
  have fail := outer g.n le_rfl
  simp only [age,g.last] at fail
  change ageAt j x a ≤ g.n ∨ j.s.U ≤ ageAt j x a + g.n + 2 at fail
  omega

theorem twoWarm.ceiling {e : j.Pending} (warm : e.twoWarm a e.v k)
    (room : 400000000 ≤ j.s.plan.R) (on : i < j.s.Q) :
    ageAt j (Nineteen.place j.s e.y i) a + 122000004 < j.s.U := by
  have full := warm.2.2.2.1 a ⟨le_rfl,le_self_add.trans warm.2.2.1⟩
    (lt_add_of_pos_right _ (mul_pos (by norm_num) (j.M.P.pos.trans_le j.M.P.ordered)))
  have age := warm.2.2.2.2 a ⟨le_rfl,le_self_add⟩
  have sz := patch_size (s:=j.s) room
  have hit := Nat.lt_of_succ_lt warm.2.1
  have gap := pitch_distance (n:=j.s.Q) full.2.1 hit i on (by omega) (by omega)
  change (stateRow j.r j.h e.y a i).age.val + 122000004 < j.s.U
  unfold openAge at age
  omega

end Stage.Pending

end
end Gacs.Paper.Frontier
