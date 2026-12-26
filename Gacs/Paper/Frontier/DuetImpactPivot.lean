module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactPass

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

def MatureLine (j : MachineStage g) (o : ℤ) (start stop : Time) (dye : Bool) :=
  ∀ p ∈ Set.Icc start stop, Cradle.Splice.Mark j o p dye (12000*j.s.Q)

/-- The last uninterrupted high row either runs across the
first clean observation after the impact or starts strictly
later, in which case its first date supplies all three passes. -/
theorem afterPivot (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (stop : w ≤ t) (warm : a+j.s.high < w)
    (voted : Cradle.Splice.Voted j o a w dye) :
    MatureLine (g:=g) j o (z+1000*j.s.high) w dye ∨
    ∃ u, z+20*j.s.high ≤ u ∧ u < w ∧
      (∀ i < j.s.Q, posAge j (pitch j o i) u < Rain.base j.s) ∧
      ∀ p ∈ Set.Icc u w, Cradle.Splice.Mark j o p dye (lossJ j.s) := by
  obtain ⟨n,ramp,minimal⟩ := Cradle.Splice.pivot j warm voted
  rcases le_or_gt (n:Time) (z+1000*j.s.high) with first|later
  · exact .inl (fun p date => ramp.2 p ⟨first.trans date.1,date.2⟩)
  right
  have unit := oneHigh j
  have pos := positive j
  cases n with
  | zero => simp at later
  | succ k =>
    let r := (↑(k+1:ℕ):Time)
    let v := (k:Time)
    have tk : r = v+1 := by simp [r,v]
    have earlier : v < r := by rw [tk];simp
    change z+1000*j.s.high < r at later
    obtain ⟨b,pay⟩ := exists_add_of_le (show 400*j.s.high ≤ r by
      rify at later pos ⊢;linarith only [later,pos,NNReal.coe_nonneg z])
    have after : z+20*j.s.high ≤ b := by
      rify at pay later pos ⊢;linarith only [pay,later,pos]
    have near : b+267*j.s.high < v := by
      rify at tk pay unit ⊢;linarith only [tk,pay,unit]
    have window : r ≤ b + reachSpan j.s := by
      rw [pay,add_comm]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (shortSpan j))
    have survey := post birth hit (b:=r) (ramp.1.trans stop) after window
    have below : ¬Cradle.Splice.Mark j o v dye (12000*j.s.Q) := stepBack ramp minimal
    have last := ramp.2 r ⟨le_rfl,ramp.1⟩
    have fee : 12000*j.s.Q ≤ lossJ j.s := by
      unfold lossJ budgetJ
      rw [show attribUnits=846302829 by decide]
      omega
    refine ⟨v,after.trans (le_self_add.trans near.le),earlier.trans_le ramp.1,?_,?_⟩
    · intro i site
      by_contra! late
      apply below
      intro m edge
      have retreat := backMark survey last near earlier.le
      obtain ⟨old,addr,col⟩ := retreat.1 m edge
      have spread := retreat.2 i site m edge
      refine ⟨⟨old.live,old.former,?_⟩,addr,col⟩
      change j.s.U-1 ≤ posAge j (pitch j o m) v + 12000*j.s.Q
      unfold Rain.base at late
      omega
    intro p range
    rcases le_total p r with early|late
    · exact (backMark survey last (near.trans_le range.1) early).1
    intro i site
    obtain ⟨m,addr,col⟩ := ramp.2 p ⟨late,range.2⟩ i site
    exact ⟨⟨m.live,m.former,m.age.trans (Nat.add_le_add_left fee _)⟩,addr,col⟩

/-- Both selected polls have been witnessed, so their
agreement pays for every surviving utility register. -/
theorem readTwo
    {r s : Fin 3} (diff : r ≠ s)
    (ready : ∀ i < j.s.Q, ∀ l, l = r ∨ l = s →
      ∃ v, Strand.Prepared (a:=Ribbon.receiver305 g) j o w dye i l v) :
    Letters (g:=g) j o w (inkAt j o w) scar := by
  intro f _ k
  have on := Scalar.inside (Ribbon.receiver305 g).scale f k
  obtain ⟨a,one⟩ := ready _ on r (.inl rfl)
  obtain ⟨b,two⟩ := ready _ on s (.inr rfl)
  rcases le_total b a with order|order
  · exact Strand.finish (a:=Ribbon.receiver305 g) f k diff order one two
  exact Strand.finish (a:=Ribbon.receiver305 g) f k diff.symm order two one
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

