module

public import Gacs.Paper.Frontier.ReceiptCoilSealLicense

/-! VERIFIER #4309. §§18–19. The sharper installed ratio pays the whole occupied phase in under one Q of drift. Both endpoints may only be partly charged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200


variable {D : Design} {δ : ℝ} {j : Stage D δ} {x : ℤ} {u t : Time}
open Reserve
theorem sealRate (run : MemberRun j.A x u t)
    (free : ∀ w ∈ Set.Icc u t, (j.A.F (j.A.h x w)).frozen.val = 0)
    (limit : t ≤ u+130*(j.s.Q:Time)*j.s.high) :
    Ballot.ageAt j x t ≤ Ballot.ageAt j x u + j.s.Q := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap : g.n ≤ 131*j.s.Q+1 := by
    by_contra! long
    have k : 131*j.s.Q + 1 < g.n := long
    have d := le_of_add_le_add_left
      ((interior_toll g run _ k).trans ((g.point k.le).2.1.trans limit))
    have ratio : 402*j.s.high ≤ 403*j.s.low := by
      unfold Level.high Level.low
      exact_mod_cast j.s.plan.lock_cost j.s.n
    have ratio' := mul_le_mul_of_nonneg_left ratio (zero_le : (0:Time) ≤ j.s.Q)
    have pos : 0 < j.s.low := j.M.P.pos
    have nonzero := mul_pos (show (0:Time) < j.s.Q by
      exact_mod_cast (by have := (stages j.s).1;omega : 0 < j.s.Q)) pos
    change (↑(131*j.s.Q:ℕ):Time)*j.s.low ≤ _ at d
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_ofNat,
      NNReal.coe_natCast,NNReal.coe_zero,Nat.cast_mul,Nat.cast_ofNat] at d ratio' nonzero
    linarith only [d,ratio',nonzero]
  have step (k) (l : k < g.n) :
      spent j (j.A.h x (g.date (k+1))) ≤ spent j (j.A.h x (g.date k)) + 1 := by
    by_cases c : j.A.h x (g.date (k+1)) = j.A.h x (g.date k)
    · rw [c]; omega
    obtain ⟨v,e,eq⟩ := PairGrid.active (A:=j.A) g run l c
    have h := g.point l.le
    have old : (j.A.F (j.A.h x v)).kind = .member := by
      rw [eq]
      exact run.live _ ⟨h.1,h.2.1⟩
    have cold : (j.A.F (j.A.h x v)).frozen.val = 0 := by
      rw [eq]
      exact free _ ⟨h.1,h.2.1⟩
    have l' := g.point (i:=k+1) l
    obtain ⟨cost,rate⟩ := Stage.price_update (j.physical (atTime j.A.h v) x _ e.called)
      old (run.live _ ⟨l'.1,l'.2.1⟩) cold
    let a := (j.A.F (j.A.h x v)).age
    let b := (j.A.F (j.A.h x (g.date (k+1)))).age
    change excess a b (j.c.wait (j.A.h x v)) (j.c.wait (j.A.h x (g.date (k+1)))) = 0 at cost
    change (b.val:ℤ) - a.val ≤ offset a b at rate
    rw [←eq]
    change 132*b.val + _ ≤ 132*a.val + _ + 1
    unfold excess at cost
    norm_num [p₁,p₀] at cost
    omega
  have bound (k) (l : k ≤ g.n) : spent j (j.A.h x (g.date k)) ≤ spent j (j.A.h x u) + k := by
    induction k with
    | zero => rw [g.first,Nat.add_zero]
    | succ k ih =>
      have := ih (Nat.le_of_succ_le l)
      have := step k l
      omega
  have total := bound g.n le_rfl
  rw [g.last] at total
  have bottom : used (j.c.wait (j.A.h x u)) < 132 := used_lt _
  unfold Reserve.spent at total
  change (j.A.F (j.A.h x t)).age.val ≤ (j.A.F (j.A.h x u)).age.val + j.s.Q
  have := (stages j.s).1
  omega

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
