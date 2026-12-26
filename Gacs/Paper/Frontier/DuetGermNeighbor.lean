module

public import Gacs.Paper.Frontier.DuetGermEarlier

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

namespace Sprout
open Time19.Chase
variable {n : ℕ}

/-- A noncentral germ observed at an ordinary age must have
an inward germ sibling whenever the inward Purge test is off. -/
theorem neighbor {d : Bool} {s : Level} (r : Cell s) (y : Cell s)
    (k : r.kind = .germ) (out : outward r (!d))
    (pos : 0 < r.age.val) (low : r.age.val+1 < s.U)
    (kin : ¬protectedNow r d → siblings r y d) :
    y.addr.val = r.addr.val + sign d ∧ y.kind = .germ ∧
      r.age.val ≤ y.age.val+1 ∧ y.age.val ≤ r.age.val+1 := by
  have no : ¬protectedNow r d := by
    intro h
    rcases h with h|h|⟨⟨i,h⟩,_⟩|⟨_,side,_⟩
    · exact Kind.noConfusion (h.1.symm.trans k)
    · simp [Kind.extension,k] at h
    · simp [k] at h
    cases d <;> simp [Thirteen.outward] at side out <;> omega
  rcases (kin no).2.2.1 with same|cross
  · refine ⟨same.2.1,same.2.2.1.mp k,?_⟩
    rcases same.1 with ⟨_,l,r⟩|⟨_,l,r⟩ <;> omega
  · rcases cross.crossing with ⟨_,l,r⟩|⟨_,l,r⟩ <;> omega

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

