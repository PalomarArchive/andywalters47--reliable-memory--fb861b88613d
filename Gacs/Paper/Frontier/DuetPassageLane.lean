module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageRead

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

/-- Data at one true pitch. The short-history calculation is
independent of the distance of this pitch from the center. -/
structure Lane (j : MachineStage g) (o x : ℤ) (a b : Time) : Prop where
  covered : FrontTests j.A x a b
  column : Seventeen.Locus.Column j.A x a b
  see : ∀ z ∈ Set.Icc a b, viewed j.A x z
  older : ∀ z ∈ Set.Icc a b,
    Twelve.colony x (atCell j.A ⟨x,z⟩).toHead = o →
    ¬Mature (atCell j.A ⟨x,z⟩) (15000000*j.s.Q)
  young : ∀ z ∈ Set.Icc a b, belonging j.A o x z → j.PaidExit x z
  short : b ≤ a+reachSpan j.s

/-- A cleared history gives the whole local view, even at an end. -/
theorem lane (W : Window (g:=g) j o a t) (on : i < j.s.Q)
    (au : a ≤ u) (uv : u ≤ v) (stop : v ≤ a+14000000000*j.s.high) :
    Lane (g:=g) j o (pitch j o i) u v := by
  have roof := stop.trans W.room
  have start : 2*j.s.high ≤ u :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans
      (W.floor.trans au)
  have span : v ≤ u+reachSpan j.s := by
    refine stop.trans (add_le_add au ?_)
    unfold reachSpan
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by have := reach_modulus j.s;omega : 14000000000 ≤ 10000000*j.s.Q)
  have area := (W.dry.paid au roof start span).check i on (pitch j o i) (by simp)
  refine ⟨W.tested au uv roof _ on,area.1,area.2,?_,?_,span⟩
  · exact fun z h => W.spent z ⟨au.trans h.1,h.2.trans roof⟩ _
  exact fun z h => W.young z ⟨au.trans h.1,h.2.trans stop⟩ _

namespace Lane
variable (R : Lane (g:=g) j o x a b)
include R

theorem run (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b)
    (held : ∀ z ∈ Set.Icc u v, Seventeen.member j.A x z) :
    MemberRun j.A x u v :=
  ⟨j.ground,uv,held,fun _ h => R.covered.check (.inl rfl)
    (au.trans h.1) (h.2.trans vb)⟩

theorem scan (done : t ≤ b) : Seventeen.Locus.Column j.A x (startRim j.s a) t := by
  have d := R.column.short done
  have e : a ≤ startRim j.s a := le_self_add
  exact {d with ready := d.ready.trans e, check := fun _ h => d.check _ ⟨e.trans_lt h.1,h.2⟩, other := fun side _ h => d.other side _ ⟨e.trans h.1,h.2⟩}

end Lane

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

