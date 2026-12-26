module

public import Gacs.Paper.Gap15.ClockZero
public import Gacs.Paper.Gap15.ClockBurnTime
public import Gacs.Paper.S17Control

/-! G · §16.4 → §20.2. Two terminal observations of a nonmember at the same port cannot be 267 maximum dwells apart in a short checked column. The later one has an unbroken live history by the old-stock argument, even for germs. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


open Seventeen.Locus
def lastOutside (x : ℤ) (u : Time) :=
  (headAt j.r j.h ⟨x,u⟩).kind.live ∧
  (headAt j.r j.h ⟨x,u⟩).kind ≠ .member ∧
  (headAt j.r j.h ⟨x,u⟩).age.val = j.s.U-1

theorem port_short (f : Gap15.funded j.s)
    (quiet : Quiet j.s j.L j.h x a v) (ready : 2*j.s.high ≤ a)
    (lo : a+j.s.high < u) (span : v ≤ a+reachSpan j.s)
    (front : j.lastOutside x u) (back : j.lastOutside x v) :
    v < u+267*j.s.high := by
  have col := j.quiet_column quiet ready
  have law := (j.protocol f).table
  have stock : Mature (atCell j.A ⟨x,v⟩) 0 := ⟨back.1,back.2.1,back.2.2.ge⟩
  have h := col.old_unbroken law j.orders span stock (Nat.zero_le _)
  have on (t) (s : t ∈ Set.Icc u v) : (j.data x t).kind.live :=
    col.old_live h (lo.trans_le s.1) s.2 law stock.live
  have chk : IntervalChecks j.M j.h x u v := by
    refine ⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
      fun t l r => (j.ground.letters _ (on t ⟨l,r⟩)).1,fun t l r => ?_⟩
    exact (j.quiet_test quiet ready (by simp : |x-x| ≤ (j.s.B:ℤ))
      ((le_self_add.trans (lo.trans_le l).le).trans_lt
        (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))) r).2
  exact j.burn_time chk on front.2.2 back.2.1


end Stage

end
end Gacs.Paper.Frontier
