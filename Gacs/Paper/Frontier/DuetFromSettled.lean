module

public import Gacs.Paper.Frontier.DuetFirstOccupancy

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

theorem firstAfterGap (owner : LastOwner (g:=g) j o x b t)
    (bv : b ≤ v) (vt : v ≤ t) (budget : t ≤ j.s.next.high)
    (recorded : candidate j.r j.h o v) (full : patient j.r j.h o v) :
    ∃ q, b ≤ q ∧ q ≤ v ∧ captures j.r j.h o q := by
  let P (n : ℕ) := b ≤ (n:Time) ∧ candidate j.r j.h o n
  obtain ⟨k,rfl⟩ := grid_candidate j.r j.h o j.gridline recorded
  have ready : P k := ⟨bv,recorded⟩
  have existsP : ∃ n, P n := ⟨k,ready⟩
  let z : Time := Nat.find existsP
  obtain ⟨since,seen⟩ := Nat.find_spec existsP
  have early : z ≤ k := Nat.cast_le.mpr (Nat.find_min' existsP ready)
  have empty : vacantBefore j.r j.h o z := by
    rintro ⟨u,prior,edge,old⟩
    rcases lt_or_ge u b with left|right
    · have size : (Nineteen.lookback j.s:Time) ≤ 600*(j.s.Q:Time)*j.s.high := by
        unfold Nineteen.lookback Level.high
        push_cast
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 600) zero_le) zero_le
      exact owner.1.2 _ _ left (since.trans (edge.trans (add_le_add_right size _)))
        (Sprout.stamped old.2.2 (show 0 < j.s.Q by have := (stages j.s).1;omega))
    obtain ⟨m,rfl⟩ := grid_candidate j.r j.h o j.gridline old
    exact Nat.find_min existsP (Nat.cast_lt (α:=Time) |>.mp prior) ⟨right,old⟩
  obtain ⟨q,le,endAt,snap,_⟩ := Nineteen.first_packet j.gridline seen (.inl empty)
    early (vt.trans (budget.trans le_add_self)) recorded full
  exact ⟨q,since.trans le,endAt,snap⟩

theorem fromSettled : FromSettled := by
  intro g j o x a w t b v d m eval init birth clear dry owner floor ready date quote voted
    start endAt short recorded full
  obtain ⟨q,bq,qv,snap⟩ := firstAfterGap owner start endAt birth.1 recorded full
  have qt := qv.trans endAt
  have firstMask : FirstShield (g:=g) j o q m := by
    refine ⟨clear.1,?_⟩
    intro f away k
    obtain ⟨inside,protected₀⟩ := clear.2 f away k
    exact ⟨inside,fun l around y range => protected₀ l around y ⟨range.1,range.2.trans qt⟩⟩
  have held : LastOwner (g:=g) j o x b q :=
    ⟨owner.1,bq,fun y p pq => owner.2.2 y p (pq.trans qt)⟩
  have ink := throughCompute firstMask (fun u l => dry u (l.trans qt)) init held snap.1.2.2
    floor ready date quote voted (qv.trans_lt short)
  have eq := seenLetters eval birth qt snap ink
  subst q
  exact ink

#print axioms firstOccupancy
#print axioms fromSettled

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

