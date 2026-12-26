module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.HueToll
public import Gacs.Paper.Frontier.HueRow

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

/-! §21.12. One generation of a color d at the outer rim. A member of color d which is old enough to send a growth arm was
preceded, about half an upper period of the next level earlier, by a row of color d on every pitch of the same body. -/
namespace Chain
namespace Seen

/-- The first member of a color on a clean body follows a mature germ row of this color, 1033Q upper dwells earlier. -/
theorem firstRow {d : Bool} (init : j.startBirth) (dry : Dry (g:=g) j o z) (born : Cradle.Splice.First j o x z d) :
    ∃ a u, u+1033*((j.s.Q:Time)*j.s.high) = z ∧ 2*j.s.high ≤ a ∧ a+267*j.s.high < u ∧
      Cradle.Splice.Voted j o a u d := by
  obtain ⟨y,b,owner,_⟩ := first_gap dry born
  obtain ⟨a₀,_,_,_,_,_,ba,_⟩ := newPass init dry owner
  have bz : b ≤ z := owner.2.1
  let H := j.s.high
  let M := (j.s.Q:Time)*H
  have pos : 0 < H := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have wide : 1000*H ≤ M := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 1000 ≤ j.s.Q by have := reach_modulus j.s;omega)) zero_le
  rw [mul_assoc] at ba
  change b = a₀+1200*M at ba
  have l : 1200*M ≤ z := (le_add_self.trans ba.ge).trans bz
  obtain ⟨u,uz⟩ := exists_add_of_le (show 1033*M ≤ z from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans l)
  rw [add_comm] at uz
  have big : 167*M ≤ u := by rify at l uz ⊢;linarith only [l,uz]
  obtain ⟨a,au⟩ := exists_add_of_le (show 100*M ≤ u from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans big)
  rw [add_comm] at au
  have floor : 2*H ≤ a := by rify at big au wide pos ⊢;linarith only [big,au,wide,pos]
  have prior : a+267*H < u := by rify at au wide pos ⊢;linarith only [au,wide,pos]
  let t' := u+533*M
  obtain ⟨v,vt⟩ := exists_add_of_le (show 2*H ≤ t' by
    unfold t';rify at big wide pos ⊢;linarith only [big,wide,pos])
  rw [add_comm] at vt
  have past : a ≤ v := by unfold t' at vt;rify at vt au wide pos ⊢;linarith only [vt,au,wide,pos]
  have earlier : t' < z := by unfold t';rify at uz wide pos ⊢;linarith only [uz,wide,pos]
  have room : z+H ≤ t'+512*j.s.Q*H := by
    rw [mul_assoc]
    change z+H ≤ t'+512*M
    unfold t';rify at uz wide pos ⊢;linarith only [uz,wide,pos]
  have safe : z ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change z ≤ a+10000000*M
    rify at uz au wide pos ⊢;linarith only [uz,au,wide,pos]
  have scan : Cradle.Splice.Survey j o v z := fun i site =>
    ⟨dry _ le_rfl i site,floor.trans past,safe.trans (add_le_add_left past _)⟩
  obtain ⟨base,old,same⟩ := Cradle.Splice.ancestor j (Sprout.funds j) scan born
    (show v+H < t' by rify at vt pos ⊢;linarith only [vt,pos]) earlier room
  have scan' : Cradle.Splice.Survey j o a t' := fun i site =>
    ⟨dry _ earlier.le i site,floor,earlier.le.trans safe⟩
  have stamp := Cradle.Splice.dated j (Sprout.funds j) scan' base old prior (by unfold oldLag t' M;ring)
  rw [same] at stamp
  exact ⟨a,u,uz.symm,floor,prior,stamp⟩

theorem generation {d : Bool} (init : j.startBirth) (dry : Dry (g:=g) j o t)
    (on : m < j.s.Q) (area : sector j.s o (pitch j o (edge j.s D m)) D)
    (here : Cradle.Splice.Owned j o (pitch j o (edge j.s D m)) t d)
    (old : Gap15.growAt j.s ≤ posAge j (pitch j o (edge j.s D m)) t) :
    ∃ a u, u < t ∧ 2*u+j.s.next.low ≤ 2*t+3600*((j.s.Q:Time)*j.s.high) ∧ 2*j.s.high ≤ a ∧
      a+267*j.s.high < u ∧ Cradle.Splice.Voted j o a u d := by
  obtain ⟨y,z,zt,born⟩ := Cradle.Splice.first j here
  obtain ⟨y₀,b₀,owner₀,near⟩ := first_gap (dryEarlier dry zt) born
  obtain ⟨y₁,b,owner⟩ := latest here.1
  have order : b₀ ≤ b := owner.2.2 _ _ (owner₀.2.1.trans zt) owner₀.1
  have fee := halfToll init dry owner on area here.1 old
  obtain ⟨a,u,uz,floor,prior,row⟩ := firstRow init (dryEarlier dry zt) born
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qp : (0:Time) < j.s.Q := by exact_mod_cast (show 0 < j.s.Q by have := reach_modulus j.s;omega)
  have mpos : 0 < (j.s.Q:Time)*j.s.high := mul_pos qp pos
  rw [mul_assoc] at near
  refine ⟨a,u,lt_of_lt_of_le (lt_of_lt_of_eq (lt_add_of_pos_right u (mul_pos (by norm_num) mpos)) uz) zt,
    ?_,floor,prior,row⟩
  rify at near order fee uz mpos ⊢
  linarith only [near,order,fee,uz,mpos]

#print axioms generation

end Seen
end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
