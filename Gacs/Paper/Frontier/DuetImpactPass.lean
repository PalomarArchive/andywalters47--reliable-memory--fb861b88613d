module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactSync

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

/-- Any complete post-hit pass produces an actual stored
vote. All locally checked clocks remain valid even when
the full run is longer than one paid lookback. -/
theorem afterPass (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z)
    (stop : w ≤ t) (after : z+20*j.s.high ≤ u) (early : u < w)
    (sheet : ∀ p ∈ Set.Icc u w, Cradle.Splice.Mark j o p dye (lossJ j.s))
    (late : ∀ i < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) w)
    (low : ∀ i < j.s.Q, posAge j (pitch j o i) u < Duet.launch j.s l)
    (site : i < j.s.Q) : Strand.Prepared (a:=Ribbon.receiver305 g) j o w dye i l u := by
  have band : Wing.Band j o u w dye l := by
    refine ⟨early,(mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans
      (le_add_self.trans after),sheet,?_,low,?_⟩
    · intro k loc v date
      exact viewAfter birth hit (after.trans date.1) (date.2.trans stop) loc
    intro k loc
    have limit := (extent j.s l).2
    unfold Rain.turn Rain.width at limit
    unfold Duet.commit Duet.launch
    have := late k loc
    omega
  exact ⟨⟨early,fun p date => sheet p date i site,band.clear i site,low _ site,late _ site⟩,
    w,band,afterSync birth hit after stop band,rfl⟩

/-- At a pivot after the impact, the full backward age
estimate uses only the physical short columns. -/
theorem backMark (area : PaidRow (g:=g) j o a b)
    (mark : Cradle.Splice.Mark j o b dye (12000*j.s.Q))
    (old : a+267*j.s.high < v) (fin : v ≤ b) :
    Cradle.Splice.Mark j o v dye (lossJ j.s) ∧
    ∀ i < j.s.Q, ∀ k < j.s.Q,
      posAge j (pitch j o i) v ≤ posAge j (pitch j o k) v + 5*j.s.Q := by
  have funds := Sprout.funds j
  have margin : 12000*j.s.Q+15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have prior : a+j.s.high < v := lt_of_le_of_lt
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _) old
  have bank (k : ℕ) (site : k < j.s.Q) : Watched j (pitch j o k) o a b := by
    obtain ⟨c,seen⟩ := area.check k site (pitch j o k) (by simp)
    obtain ⟨m,base,_⟩ := mark k site
    exact ⟨Cradle.Splice.rewind (j.table funds) j.orders c seen area.span base m margin le_rfl le_rfl,
      c,seen,area.span⟩
  constructor
  · intro k site
    obtain ⟨x,y,⟨h⟩⟩ := (bank k site).run v prior fin
    exact ⟨x,y,(Cradle.Splice.flows (Cradle.Splice.fixed j) h).trans (mark k site).2.2⟩
  intro i hi k hk
  exact diffuse (f:=fun r => posAge j (pitch j o r) v) (n:=j.s.Q)
    (fun r h => skew j funds h (bank r (by omega)) (bank _ h) old fin) i k hi hk
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

