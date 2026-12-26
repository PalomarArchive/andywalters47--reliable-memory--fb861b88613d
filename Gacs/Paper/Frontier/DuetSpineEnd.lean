module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineVisit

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

namespace Window
variable (W : Window (g:=g) j o a t)
include W

/-- The outer endpoint needs only its actual inward contact. A first
loss after the tip visit would have read both this joint and the
legitimate outer end. -/
theorem endHeld (D : Bool) (after : a+6600000000*j.s.high ≤ v)
    (roof : v ≤ a+9500000000*j.s.high) :
    belonging j.A o (pitch j o (edge j.s D 0)) v := by
  let x := pitch j o (edge j.s D 0)
  have size : 500 < j.s.Q := by have := reach_modulus j.s;omega
  have side : sector j.s o x D := by
    apply (sectorIndex (by omega : 0 < j.s.Q)).mpr
    cases D <;> simp [Twelve.center] <;> omega
  have second : sector j.s o (site j x D 1) D := by
    unfold x
    rw [nextEdge (by omega)]
    apply (sectorIndex (by omega : 0+1 < j.s.Q)).mpr
    cases D <;> simp [Twelve.center] <;> omega
  obtain ⟨w,low,charge,atW⟩ := W.visit side
  have av := le_self_add.trans after
  have end' : v ≤ a+14000000000*j.s.high :=
    roof.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have safe := W.tested le_rfl av (end'.trans W.room) _
    (edgeInside j.s (by omega : 0 < j.s.Q) D)
  have aw := le_self_add.trans low
  have wv := le_self_add.trans (charge.trans after)
  have init := atW w ⟨le_rfl,le_self_add⟩
  have guard (u : Time) (h : u ∈ Set.Icc w v) := safe.check (.inl rfl) (aw.trans h.1) h.2
  refine stillHere ⟨j.ground,wv,?_,guard⟩ init
  intro z time
  by_contra lost
  obtain ⟨r,wr,rz,sw,exit,live⟩ := firstExit j.ground.regular.right j.ground.regular.finite
    (x:=x) (P:=fun d => (j.A.F d).kind = .member) time.1 init.2 lost
  have rv := rz.trans time.2
  have later : w+3*j.s.high < r := lt_of_not_ge fun h => exit (atW r ⟨wr.le,h⟩).2
  obtain ⟨u,read,_⟩ := outgoing (j:=j) wr (guard r ⟨wr.le,rv⟩) sw
    (fun _ h => live _ h.1 h.2)
  have wu : w ≤ u := le_of_add_le_add_right
    ((add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 3)) w).trans (later.trans read.short).le)
  have uv := read.before.le.trans rv
  have here := stillHere (j:=j) (b:=u) ⟨j.ground,wu,
    fun _ h => live _ h.1 (h.2.trans_lt read.before),
    fun _ h => guard _ ⟨h.1,h.2.trans uv⟩⟩ init
  have hit := W.force side second (low.trans wu) (uv.trans roof) here
  apply (W.young _ ⟨aw.trans wu,uv.trans end'⟩ _ here read exit).2
  intro dir
  by_cases eq : dir = D
  · subst dir
    left
    apply sibling_support j.ground (guard u ⟨wu,uv⟩) hit.2
    have border : near j.A x D = site j x D 1 := by
      change Ten.shift x D j.s.B = _
      cases D <;> simp [Ten.shift,site,Locus.ray,sign,sub_eq_add_neg]
    change Seventeen.member j.A (Gap15.near j.A x D) u
    rw [border]
    exact hit.1.2
  right
  have key := (seedHere (j:=j) (n:=edge j.s D 0) here).2
  change (atCell j.A ⟨x,u⟩).addr.val = _ at key
  change endCell dir (atCell j.A ⟨x,u⟩).toHead
  unfold endCell Twelve.index
  rw [key]
  change (edge j.s D 0:ℤ) % (j.s.Q:ℤ) = Twelve.endAddr j.s dir
  have bound := edgeInside j.s (by omega : 0 < j.s.Q) D
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  cases dir <;> cases D <;> simp [edge,Twelve.endAddr] at eq ⊢
  omega

end Window

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

