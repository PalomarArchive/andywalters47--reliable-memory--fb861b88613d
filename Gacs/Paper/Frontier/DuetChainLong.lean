module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetChainBridge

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

theorem aimPitch (on : i < j.s.Q)
    (side : if D then (i:ℤ)+64 ≤ Twelve.center j.s else Twelve.center j.s+64 ≤ (i:ℤ)) :
    aimed j.s o (pitch j o i) D 64 :=
  ⟨(i:ℤ),rfl,by unfold innerAddr;omega,by simpa using side⟩

theorem slotIn (s : Level) (lim : i ≤ 128) : slot s i < s.Q := by
  have := reach_modulus s
  unfold slot Twelve.center
  omega


namespace PaidBand
variable (W : PaidBand (g:=g) j o a t)
include W

theorem roll (au : a ≤ u) (cap : u ≤ a+3000000000000*j.s.high) :
    Window (g:=g) j o u t := by
  have end' : u+14000000000*j.s.high ≤ a+3014000000000*j.s.high := by
    refine (add_le_add_left cap _).trans ?_
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact ⟨W.dry.later au,W.row,W.floor.trans au,
    fun _ h => W.spent _ ⟨au.trans h.1,h.2⟩,end'.trans W.room,
    fun _ h => W.paid _ ⟨au.trans h.1,h.2.trans end'⟩⟩

theorem horizon : a+3000000000000*j.s.high ≤ t :=
  (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans W.room

theorem side (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (way : aimed j.s o x D 64) :
    belonging j.A o x v ∧ joining (g:=g) j o x D v := by
  obtain ⟨d,eq⟩ := exists_add_of_le date.1
  rw [add_right_comm] at eq
  have earlier : a+d ≤ a+3000000000000*j.s.high :=
    le_self_add.trans (eq.ge.trans date.2)
  refine sixtyFour (W.roll le_self_add earlier) eq.ge ?_ way
  rw [eq,add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem throughout (on : i < j.s.Q)
    (au : a ≤ u) (uv : u ≤ v) (stop : v ≤ a+3014000000000*j.s.high) :
    Lane (g:=g) j o (pitch j o i) u v := by
  have roof := stop.trans W.room
  have start : 2*j.s.high ≤ u :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans
      (W.floor.trans au)
  have span : v ≤ u+reachSpan j.s := by
    refine stop.trans (add_le_add au ?_)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := stockWidth j;omega : 3014000000000 ≤ 10000000*j.s.Q)
  have area := (W.dry.paid au roof start span).check i on (pitch j o i) (by simp)
  refine ⟨(W.roll le_rfl le_self_add).tested au uv roof _ on,area.1,area.2,?_,?_,span⟩
  · exact fun z h => W.spent z ⟨au.trans h.1,h.2.trans roof⟩ _
  exact fun z h => W.paid z ⟨au.trans h.1,h.2.trans stop⟩ _

theorem panel : Panel (g:=g) j o a (a+3000000000000*j.s.high) := by
  refine ⟨fun i h => W.throughout (slotIn _ h) le_rfl le_self_add
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _),?_⟩
  intro v date i boundary
  have := reach_modulus j.s
  rcases boundary with rfl|rfl
  · apply (W.side date (aimPitch (D:=true) (i:=slot j.s 0) (slotIn _ (by omega)) ?_)).1
    simp only [slot,Twelve.center,↓reduceIte];omega
  apply (W.side date (aimPitch (D:=false) (i:=slot j.s 128) (slotIn _ le_rfl) ?_)).1
  simp only [slot,Twelve.center,Bool.false_eq_true,↓reduceIte];omega

end PaidBand

namespace Extended
variable (W : Extended (g:=g) j o a t)
include W

theorem roll (au : a ≤ u) (cap : u ≤ a+3000000000000*j.s.high) :
    Window (g:=g) j o u t :=
  W.paidBand.roll au cap

theorem horizon : a+3000000000000*j.s.high ≤ t :=
  W.paidBand.horizon

theorem side (date : v ∈ Set.Icc (a+6600000000*j.s.high) (a+3000000000000*j.s.high))
    (way : aimed j.s o x D 64) :
    belonging j.A o x v ∧ joining (g:=g) j o x D v :=
  W.paidBand.side date way

theorem throughout (on : i < j.s.Q)
    (au : a ≤ u) (uv : u ≤ v) (stop : v ≤ a+3014000000000*j.s.high) :
    Lane (g:=g) j o (pitch j o i) u v :=
  W.paidBand.throughout on au uv stop

theorem panel : Panel (g:=g) j o a (a+3000000000000*j.s.high) :=
  W.paidBand.panel

end Extended


end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

