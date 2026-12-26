module

public import Race.Relay
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CradleBoundary

/-! §§12, 14.12. A standing germ adds an age only every `p₁` calls, so in the time
one capture takes it grows by at most 23 ages, whatever its size. -/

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
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}

/-- The age of a germ that stays a germ, against the number of calls. -/
theorem paced (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (early : a ≤ b) (cap : b ≤ byFinish p.plan j.n + 3*j.s.high)
    (stay : ∀ t ∈ Set.Icc a b, (j.data y t).kind = .germ) :
    ∃ n : ℕ, a+(n:Time)*j.M.P.lower ≤ b+j.M.P.lower ∧
      p₁*(j.data y b).core.val.age.val + 1 ≤ p₁*(j.data y a).core.val.age.val + n + 1 + p₁ := by
  let A := (j.data y a).core.val.age.val
  have start : prepaid A (0+1) (j.data y a) :=
    ⟨stay a ⟨le_rfl,early⟩,by change p₁*A + 1 ≤ p₁*A + (0+1) + _; omega⟩
  have charged : j.fundedAt y a b (fun n => prepaid A (n+1)) := by
    apply Stage.pay_calls _ early _ start (fun _ _ h =>
      h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro v newer prior _ u _ _ _ step n _ h
      exact h.step step (stay v ⟨newer.le,prior⟩)
    exact fun _ _ prior => dayGuard loc safe (prior.trans cap)
  obtain ⟨n,spent,h,_⟩ := charged
  have bound := (j.data y b).marchWait.isLt
  have enough : p₁*(j.data y b).core.val.age.val + 1 ≤ p₁*A + (n+1) + (j.data y b).marchWait.val := h.2
  refine ⟨n,spent,?_⟩
  change p₁*(j.data y b).core.val.age.val + 1 ≤ p₁*A + n + 1 + p₁
  omega

/-- One capture costs a standing germ at most 23 ages. -/
theorem slow (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (early : a ≤ b) (cap : b ≤ byFinish p.plan j.n + 3*j.s.high)
    (stay : ∀ t ∈ Set.Icc a b, (j.data y t).kind = .germ)
    (span : b ≤ a+(4+responseCalls:Time)*j.s.high) :
    (j.data y b).core.val.age.val ≤ (j.data y a).core.val.age.val + 23 := by
  obtain ⟨n,spent,bill⟩ := paced loc safe early cap stay
  have ratio : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have pos : 0 < j.M.P.lower := (limits j.s).2.2.1
  change b ≤ a+(4+responseCalls:Time)*j.M.P.upper at span
  have calls : n ≤ 406 := by
    rw [←Nat.cast_le (α:=Time)]
    refine le_of_mul_le_mul_right ?_ pos
    have rc : (responseCalls:Time) = 266 := by norm_num [responseCalls,p₁,p₀]
    rw [rc] at span
    rify at spent span ratio pos ⊢
    linarith
  simp only [show p₁ = 132 by rfl] at bill
  omega

/-- After one capture the newborn, if it stands, still has the price of the rest of its run. -/
theorem Taking.goes (h : Taking j y r L u v) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (safe : inner p.plan j.n x y)
    (paid : funded ((sight j y u).side r).2.sprout)
    (turn : facing ((sight j y u).side r).2.sprout (!r))
    (early : ((sight j y u).side r).2.sprout.age.val < Gap15.stopAt j.s)
    (more : (centerDist ((sight j y u).side r).2.sprout.toCell).toNat + 1 <
      ((sight j y u).side r).2.sprout.size.val)
    (inside : germEnd j.s false < (j.data y v).sprout.addr.val ∧
      (j.data y v).sprout.addr.val < germEnd j.s true)
    (last : (j.data y v).sprout.ends (!r) = (j.data y v).sprout.addr)
    (due : 20*((sight j y u).side r).2.sprout.stageStart.val + 3*(j.s.plan.R*((sight j y u).side r).2.sprout.size.val) ≤
      20*((sight j y u).side r).2.sprout.age.val)
    (later : v ≤ t) (span : t ≤ v+(4+responseCalls:Time)*j.s.high)
    (cap : t ≤ byFinish p.plan j.n + 3*j.s.high)
    (stay : ∀ q ∈ Set.Icc v t, (j.data y q).kind = .germ)
    (size : (j.data y t).sprout.size = (j.data y v).sprout.size)
    (addr : (j.data y t).sprout.addr = (j.data y v).sprout.addr)
    (stop : (j.data y t).sprout.stageEnd = (j.data y v).sprout.stageEnd) :
    funded (j.data y t).sprout :=
  funded.later (h.relays paid turn early more inside last due).2.2.2.2 size addr stop
    (slow loc safe later cap stay span)

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.slow
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Taking.goes
