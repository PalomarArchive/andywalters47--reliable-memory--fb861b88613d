module

public import Gacs.Paper.Frontier.DuetGermLast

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

/-- A nonzero germ activation has the raw address of the next
outward pitch and the age of the actual issuing neighbor. -/
theorem donor (c : Seventeen.Locus.Column j.A x a t)
    (start : a ≤ u) (endAt : u ≤ t)
    (call : producedAt j.A x u b) (hold : holdsUntil j.A x u b)
    (sleep : (j.data x u).kind = .latent)
    (new : (j.data x b).kind = .germ) (old : 0 < posAge j x b) :
    ∃ d, outward (atCell j.A ⟨x,b⟩) (!d) ∧
      let y := Gap15.near j.A x d
      (j.data y u).kind = .germ ∧ addrAt j.A ⟨y,u⟩ = addrAt j.A ⟨x,b⟩ + sign d ∧
      posAge j y u = posAge j x b := by
  have off : ¬(atCell j.A ⟨x,u⟩).kind.live := fun h => h.2 sleep
  have live : (atCell j.A ⟨x,b⟩).kind.live := by
    change (j.data x b).kind.live
    rw [new]
    trivial
  have law := j.table (funds j)
  rcases law.inward call hold off live (.inl new) with zero|⟨d,grant⟩
  · exact (old.ne' zero.2).elim
  let y := Gap15.near j.A x d
  have gift := grant.germWish new
  have info := grant.copy law c.width
  obtain ⟨_,_,_,sent⟩ := recent_input c.ground (c.other d u ⟨start,endAt⟩)
    info.1 (c.ready.trans start)
  have site : y = x + sign d*j.s.B := by
    unfold y Gap15.near
    rw [c.width]
    cases d <;> simp [Ten.shift,sign,sub_eq_add_neg]
  have base : x = baseAt j.A ⟨x,b⟩ + addrAt j.A ⟨x,b⟩ * j.s.B :=
    sub_eq_iff_eq_add.mp rfl
  have pos : addrAt j.A ⟨y,u⟩ = addrAt j.A ⟨x,b⟩ + sign d :=
    matchPitch (c:=atCell j.A ⟨y,u⟩) base info.2.1 (sign d) site
  have read := j.physical _ _ _ sent
  exact ⟨d,Pressure.inwardStep (a:=atCell j.A ⟨x,b⟩) (r:=d) read gift.1 gift.2 pos,
    gift.1,pos,congrArg Fin.val info.2.2.2⟩

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

