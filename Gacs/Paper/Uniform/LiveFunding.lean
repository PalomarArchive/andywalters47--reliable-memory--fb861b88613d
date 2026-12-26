module

public import Gacs.Paper.Uniform.LivePassFreeze
public import Gacs.Paper.Uniform.Choice
public import Gacs.Paper.Lift21.Route

/-! I → F. No oracle for space. Choose the actual layout only
after the serialized program and mailbox count are fixed. It
supports the clean proof on every level at the requested exponent. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Eleven
variable {q : ℕ} {p : Plan}

theorem payable (v : Literal p (2*q)) (c : ℝ) (hc : 1 < c)
    (K : ℕ) (positive : 2^19 ≤ K) (cutoff : ℕ) :
    ∃ g : Eleven.Layout, Lift21.Margins c g ∧ g.K = K ∧ g.h = 2*q+1 ∧ cutoff ≤ g.R ∧
      ∀ n (y : Wave.Triple ⟨g,n⟩), Funded v (task y) := by
  let C := Store.coefficient Access.fixed (2*q+1)
  let B := max (max cutoff (calendarFee p.setup)) (max (2*SelfOrg.cost) Lift21.wideEnough)
  have pos : 0 ≤ Lift21.speed := by
    have := Lift21.spare_pos
    unfold Lift21.speed; positivity
  obtain ⟨g,k,h,_,_,bound,rich,ok,_,slack⟩ :=
    Fabric.simultaneous (machine v) C K q B (by omega)
      (Lift21.speed*(2*c+17)) (mul_nonneg pos (by linarith))
  obtain ⟨⟨extra,fee⟩,large,wide⟩ := (show (cutoff ≤ g.R ∧ calendarFee p.setup ≤ g.R) ∧
      2*SelfOrg.cost ≤ g.R ∧ Lift21.wideEnough ≤ g.R from by
        simpa only [B,max_le_iff] using bound)
  refine ⟨g,⟨⟨rich,large⟩,?_,wide⟩,k,h,extra,?_⟩
  · rw [SelfOrg.rate,← mul_assoc]; exact slack
  intro n y
  refine ⟨rfl,?_,rich,?_,fee,k.ge.trans' positive⟩
  · change g.h - 1 = 2*q
    omega
  change Fabric.threshold ((machine v).rules calls) (Store.coefficient Access.fixed g.h) g.h ≤ g.R
  rw [show Store.coefficient Access.fixed g.h = C by rw [h]]
  exact ok

/-- The literal information pass uses actual field numbers through
127. A single fixed program and all 128 physical boxes suffice for
the clean execution proof, with unbounded R available. -/
theorem sized (setup : ℕ) (c : ℝ) (hc : 1 < c)
    (K : ℕ) (positive : 2^19 ≤ K) (cutoff : ℕ) :
    ∃ g : Eleven.Layout, Lift21.Margins c g ∧ g.K = K ∧ g.h = 129 ∧ cutoff ≤ g.R ∧
      ∀ n (y : Wave.Triple ⟨g,n⟩), Funded (literal setup 128) (task y) :=
  payable (q := 64) (literal setup 128) c hc K positive cutoff

end
end Gacs.Paper.Uniform.Live.Systematic
