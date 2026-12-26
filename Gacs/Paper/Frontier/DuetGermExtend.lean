module

public import Gacs.Paper.Frontier.DuetGermWalk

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

theorem Walk.extend
    (patch : Patch (g:=g) j o X a w t)
    (warm : ∀ k ≤ 43, Warm (g:=g) j ((ray j.s X D).place k) w)
    (endAt : v ≤ t) (l : n < 43)
    (run : Walk (g:=g) j X D w v n τ) :
    ∃ σ, Walk (g:=g) j X D w v (n+1) σ := by
  obtain ⟨c,vis,_⟩ := patch.sc _ (around j.s X D l.le)
  have time := run.days n le_rfl
  have age := run.present n le_rfl
  rw [show 44-n = 44-(n+1)+1 by omega] at age
  obtain ⟨d,u,wu,uv,price,side,gap,index,next⟩ := inward c vis patch.start
    ⟨time.1,time.2.trans endAt⟩ patch.span (warm n l.le) age
  obtain ⟨rfl,dir⟩ := orient run.axis side
  rw [more] at index next
  let σ := Function.update τ (n+1) u
  have fresh : σ (n+1) = u := Function.update_self _ _ _
  have prior (k) (m : k ≤ n) : σ k = τ k := Function.update_of_ne (by omega) _ _
  refine ⟨σ,?_,?_,?_,?_,?_⟩
  · intro k m
    rcases Nat.eq_or_lt_of_le m with rfl|h
    · rw [fresh]; exact ⟨wu.le,uv.trans time.2⟩
    rw [prior _ (by omega)]
    exact run.days _ (by omega)
  · intro k m
    rcases Nat.eq_or_lt_of_le m with rfl|h
    · rw [fresh]
      exact (run.lag n le_rfl).trans ((add_le_add_left price _).trans (by push_cast; exact le_of_eq (by ring)))
    rw [prior _ (by omega)]
    exact run.lag _ (by omega)
  · intro k m
    rcases Nat.eq_or_lt_of_le m with rfl|h
    · rw [fresh]; exact next
    rw [prior _ (by omega)]
    exact run.present _ (by omega)
  · rw [fresh,index]; exact dir
  · intro k m
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|h
    · rw [fresh,prior _ le_rfl]; exact ⟨uv,gap⟩
    rw [prior _ h,prior _ h.le]
    exact run.linked _ h

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

