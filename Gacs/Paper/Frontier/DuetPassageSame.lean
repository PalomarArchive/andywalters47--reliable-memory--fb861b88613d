module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageWrite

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


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

/-- Between calls, an unchanged pair of member ages reproduces
any later contact on the same two continuous lives. -/
theorem sameContact (left : MemberRun j.A x a c)
    (right : MemberRun j.A (near j.A x D) a c)
    (au : a ≤ u) (uc : u ≤ c) (met : j.contact x D c)
    (ex : (j.markAt x c).age = (j.markAt x u).age)
    (ey : j.h (near j.A x D) c = j.h (near j.A x D) u) : j.contact x D u := by
  have addr := (j.stored (Sprout.funds j) left left.first le_rfl).trans
    (j.stored (Sprout.funds j) left au uc).symm
  have same : consistentTime (j.markAt x u).toCell (j.markAt (near j.A x D) u).toCell := by
    have past : consistentTime (j.markAt x c).toCell (j.markAt (near j.A x D) c).toCell := by
      rcases met.2.2.1 with m|m
      · exact Or.inl m.1
      exact Or.inr m.crossing
    have sy : j.markAt (near j.A x D) c = j.markAt (near j.A x D) u :=
      congrArg (fun m => markedData (j.cell m).2) ey
    rw [sy] at past
    change (j.markAt x c).toCell.age = (j.markAt x u).toCell.age at ex
    change (j.markAt x c).toCell.addr = (j.markAt x u).toCell.addr at addr
    simp only [consistentTime,common,straddle,Thirteen.ahead,centerDist,layer,cutPair,ex,addr] at past ⊢
    exact past
  suffices ∀ {l r : Cell j.s}, Matched l r D → consistentTime l r → siblings l r D from
    this (Lasting.frame (Sprout.funds j) left right au uc le_rfl met) same
  intro l r m h
  obtain ⟨⟨lm,px⟩,⟨rm,py⟩,p,f⟩ := m
  refine ⟨by simp [lm,Kind.live],by simp [rm,Kind.live],?_,f,by simp [gAgree,lm]⟩
  rcases h with v|v
  · exact Or.inl ⟨v,p,by simp [lm,rm],by simp [growthLink,rm],by simp [growthLink,lm]⟩
  exact Or.inr ⟨by rw [Twelve.index,Twelve.index,Int.emod_eq_of_lt py.1 py.2,Int.emod_eq_of_lt px.1 px.2,p],
    v,by simp [validCut,lm],by simp [validCut,rm]⟩

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

