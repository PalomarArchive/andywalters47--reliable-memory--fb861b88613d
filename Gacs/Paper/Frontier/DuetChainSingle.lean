module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainCount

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

namespace Change
variable (C : Change (g:=g) j o a b u v)
include C

/-- On a flat step, a formerly absent member earns only one edge,
even if both neighboring sites update simultaneously. -/
theorem single (eq : score (g:=g) j o a v = score (g:=g) j o a u)
    (cap : i < 127) (absent : ¬onRow (g:=g) j o (i+1) u)
    (left : firm (g:=g) j o (siteAt (g:=g) j o i) true a v)
    (right : firm (g:=g) j o (siteAt (g:=g) j o (i+1)) true a v) : False := by
  let F := holes (g:=g) j o u \ holes (g:=g) j o v
  let M := edges (g:=g) j o a v \ edges (g:=g) j o a u
  choose! f mf proof using fun i (z : i ∈ F) => C.award z
  have into : Set.MapsTo f (↑F) (↑M) := fun i h => mf i h
  have inj : Set.InjOn f (↑F) := by
    intro i hi k hk eq
    exact (proof i hi).unique (eq.symm ▸ proof k hk)
  have lost := C.losses
  have sums :
      score (g:=g) j o a u + M.card +
        (holes (g:=g) j o v \ holes (g:=g) j o u).card =
      score (g:=g) j o a v + F.card +
        (edges (g:=g) j o a u \ edges (g:=g) j o a v).card := by
    let E := edges (g:=g) j o a
    let H := holes (g:=g) j o
    have a₁ := Finset.card_sdiff_add_card_inter (E u) (E v)
    have a₂ := Finset.card_sdiff_add_card_inter (E v) (E u)
    have b₁ := Finset.card_sdiff_add_card_inter (H u) (H v)
    have b₂ := Finset.card_sdiff_add_card_inter (H v) (H u)
    rw [Finset.inter_comm] at a₂ b₂
    unfold score M F
    unfold E at a₁ a₂
    unfold H at b₁ b₂
    omega
  have both {k : ℕ} (ok : k < 128) (touch : k = i ∨ k = i+1)
      (edge : firm (g:=g) j o (siteAt (g:=g) j o k) true a v) : k = f (i+1) := by
    have gain : k ∈ M := by
      refine Finset.mem_sdiff.mpr ⟨memLink.mpr ⟨ok,edge⟩,fun old => absent ?_⟩
      have sides := pair (memLink.mp old).2
      rcases touch with rfl|rfl
      · exact sides.2
      exact sides.1
    obtain ⟨y,hy,ey⟩ := Finset.surjOn_of_injOn_of_card_le f into inj (by omega) gain
    rw [← ey]
    have paid := proof y hy
    have ry : y = i+1 := by
      rw [ey] at paid
      rcases touch with rfl|rfl <;>
        rcases paid with ⟨e,_,yes,_⟩|⟨e,_,yes,_⟩ <;> first | exact e | exact (absent yes).elim
    exact congrArg f ry
  exact (Nat.ne_of_lt (Nat.lt_succ_self i)) ((both (by omega) (.inl rfl) left).trans
    (both (by omega) (.inr rfl) right).symm)


end Change

end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

