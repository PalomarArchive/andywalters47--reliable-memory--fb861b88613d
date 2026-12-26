module

public import Gacs.Paper.Frontier.DuetFirstOccupiedGoal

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

/-- The next switch is paid by one lower dwell. There cannot be
two such payments before the first upper deadline. -/
theorem firstHeld {D : Design} {δ : ℝ} (k : Stage D δ) (start : v ≤ t)
    (early : t ≤ k.M.P.upper)
    (checks : ∀ u ≤ t, Fourteen.guard k.M k.h o u true)
    (fresh : Control.firstRead (k.data o v)) :
    k.present o t := by
  have pos : k.present o v := (D.present _ _).mpr (by
    change (k.data o v).kind ≠ .vac;rw [fresh.1];decide)
  by_contra off
  obtain ⟨u,vu,ut,sw,dead,live⟩ := Seventeen.firstExit
    (x:=o) (P:=k.M.L.present) k.ground.regular.right k.ground.regular.finite start pos off
  obtain ⟨r,sr,next,_⟩ := Thirteen.prior k.ground.regular.finite (zero_le.trans_lt vu) sw
  have inside : k.present o r := by
    have ok := live (max v r) (le_max_left _ _) (max_lt vu next.1)
    rw [throughout k.ground.regular.right next (le_max_right _ _) (max_lt vu next.1)] at ok
    exact ok
  have pay := Fourteen.lower k.ok.2 sr next inside (own_guard _ (checks _ ut))
  have rv : r ≤ v := by
    by_contra! vr
    obtain ⟨h,sh,seq,_⟩ := Thirteen.prior k.ground.regular.finite (zero_le.trans_lt vr) sr
    have priorOn : k.present o h := by
      have ok := live (max v h) (le_max_left _ _) ((max_lt vr seq.1).trans next.1)
      rw [throughout k.ground.regular.right seq (le_max_right _ _) (max_lt vr seq.1)] at ok
      exact ok
    have startH := Fourteen.lower k.ok.2 sh seq priorOn
      (own_guard _ (checks _ (next.1.le.trans ut)))
    have limit : k.s.high < k.s.low+k.s.low := by
      have small := (limits k.s).2.2.2.2
      have positive := (limits k.s).2.2.1
      rify at small positive ⊢
      linarith
    exact limit.not_ge (((add_le_add_left (le_add_self.trans startH) _).trans pay).trans
      (ut.trans early))
  obtain ⟨q,_,_,_,same,act⟩ := Fourteen.observation k.ok.2 k.ground.regular.right
    k.ground.regular.finite sr next inside (checks _ ut)
  have seen : Control.firstRead (k.inputAt o q).center.2 := by
    change Control.firstRead (k.cell (k.h o q)).2
    change k.h o q = k.h o r at same
    have held : k.h o v = k.h o r := throughout k.ground.regular.right next rv vu
    rw [same,←held]
    exact fresh
  have germ : (k.data o u).kind = .germ := (k.physical _ _ _ act).kind.trans (Control.instant seen)
  exact dead ((D.present _ _).mpr (by change (k.data o u).kind ≠ .vac;rw [germ];decide))

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

