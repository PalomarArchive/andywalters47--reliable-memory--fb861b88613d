module

public import Survey23.Mark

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

namespace Chain
namespace Interior

namespace Ramp
variable (ramp : Ramp (g:=g) j o a b u v i D)
include ramp

/-- The issuer of a surviving child was sampled before the
mark cutoff. At the end the child still has the whole remaining
budget and a strictly larger load. -/
theorem descend (left : n+2 ≤ i) (right : i+n+2 ≤ 500)
    (space : u+length j.s (n+1) ≤ v) :
    ∃ q c, u < q ∧ q+length j.s n ≤ c ∧ c ≤ v ∧
      Ramp (g:=g) j o a b q c (nextTo i D) D ∧
        ∀ z ∈ Set.Icc q c, loadAt j.fields ⟨siteAt (g:=g) j o i,z⟩ <
          loadAt j.fields ⟨siteAt (g:=g) j o (nextTo i D),z⟩ := by
  let w := u+3200108*j.s.high+length j.s n
  have paid : u+3200107*j.s.high ≤ w :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add
  have full : w+6000*j.s.high+100*j.s.high ≤ v := by
    refine le_trans ?_ space
    unfold w length
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    calc
      _ = u+(n:Time)*(3210000*j.s.high)+(3200108+6000+100)*j.s.high := by ring
      _ ≤ u+(n:Time)*(3210000*j.s.high)+3210000*j.s.high := by
        gcongr;norm_num
      _ = _ := add_assoc _ _ _
  obtain ⟨c,h,met⟩ := ramp.meeting paid full
  have late := paid.trans h.1
  have warm : u+100*j.s.high ≤ c :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
  have room := (add_le_add_left h.2 _).trans full
  have cv := le_self_add.trans room
  obtain ⟨p,q,uq,gift,clear,rise⟩ := ramp.bill warm room met
  have early : p < u+3200107*j.s.high := by
    by_contra! after
    rw [ramp.marked after ((add_le_add_left (gift.prior.le.trans gift.latest) _).trans room)] at clear
    cases clear
  have end' := gift.early
  rw [ramp.peer.column.high] at end'
  have stop : q ≤ u+3200108*j.s.high := by
    refine (end'.le.trans (add_le_add_left early.le _)).trans ?_
    rw [add_assoc,←add_one_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  rw [ramp.adjacent.1] at gift rise
  have level : flat (g:=g) j o a b u c := fun z k => ramp.level z ⟨k.1,k.2.trans cv⟩
  obtain ⟨⟨lo,hi⟩,front⟩ := birthEnd ramp.panel ramp.start level
    (by unfold nextTo;split <;> omega) (by unfold nextTo;split <;> omega) uq gift
  refine ⟨q,c,uq,(add_le_add_left stop _).trans h.1,cv,
    ⟨ramp.panel,ramp.start.trans uq.le,?_,
      (cv.trans ramp.span).trans (add_le_add_left uq.le _),hi.le,?_,gift.kept,front⟩,rise⟩
  · intro z k
    obtain ⟨e,zb⟩ := level z ⟨uq.le.trans k.1,k.2⟩
    exact ⟨e.trans (level q ⟨uq.le,gift.latest⟩).1.symm,zb⟩
  split
  · exact hi
  exact lo

end Ramp


end Interior
end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
