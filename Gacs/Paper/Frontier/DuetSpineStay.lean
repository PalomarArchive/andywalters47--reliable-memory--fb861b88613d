module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.S17.Relight.Lasting
public import Gacs.Paper.S17.ScarPrice
public import Gacs.Paper.Frontier.DuetSpineCarry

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
namespace Zone
variable (R : Zone (g:=g) j o y D a b)
include R

/-- A real meeting keeps the joint if the two sites remain active.
The clock hypotheses are inferred from the two physical histories. -/
theorem pairHeld (cnt : i+1 ≤ 120) (start : a ≤ w) (warm : w+41*j.s.high ≤ c)
    (ct : c ≤ t) (done : t ≤ b)
    (left : ∀ z ∈ Set.Icc w t, belonging j.A o (site j y D i) z)
    (right : ∀ z ∈ Set.Icc w t, Seventeen.member j.A (site j y D (i+1)) z)
    (met : j.contact (site j y D i) D c) : j.contact (site j y D i) D t := by
  have wt := le_self_add.trans (warm.trans ct)
  refine Lasting.permanent (Sprout.funds j)
    (R.run (by omega) start wt done (fun z h => (left z h).2)) ?_ warm ct met
  rw [R.nextPitch]
  exact R.run cnt start wt done right

/-- A joint established for a full 42 upper dwells has no hostile
outstanding command. Inward support keeps the middle member alive. -/
theorem carryOld (cnt : i+1 ≤ 120) (start : a ≤ w) (warm : w+42*j.s.high ≤ c)
    (ct : c ≤ t) (done : t ≤ b)
    (left : ∀ z ∈ Set.Icc w t, belonging j.A o (site j y D i) z)
    (prior : shored (g:=g) j o y D i w c)
    (sh : shored (g:=g) j o y D (i+1) w t) :
    MemberRun j.A (site j y D (i+1)) w t := by
  have wc := le_self_add.trans warm
  have wt := wc.trans ct
  have arc (v) (k : v ∈ Set.Icc w c) := prior v k (left v ⟨k.1,k.2.trans ct⟩)
  have early := arc w ⟨le_rfl,wc⟩
  have met := (arc c ⟨wc,le_rfl⟩).2
  have margin : w+41*j.s.high+j.s.high ≤ c := by
    rw [add_assoc,←add_one_mul,show (41:Time)+1=42 by norm_num]; exact warm
  have warm' := le_self_add.trans margin
  refine R.run cnt start wt done ?_
  intro z time
  by_contra gone
  obtain ⟨r,wr,rz,sw,exit,live⟩ := firstExit j.ground.regular.right j.ground.regular.finite
    (x:=site j y D (i+1)) (P:=fun d => (j.A.F d).kind = .member) time.1 early.1.2 gone
  have cr : c < r := lt_of_not_ge (fun h => exit (arc r ⟨wr.le,h⟩).1.2)
  have rt := rz.trans time.2
  obtain ⟨u,read,_⟩ := outgoing (j:=j) wr
    ((R.safe _ cnt).check (.inl rfl) (start.trans wr.le) (rt.trans done))
    sw (fun _ h => live _ h.1 h.2)
  have room : w+41*j.s.high ≤ u :=
    le_of_add_le_add_right (margin.trans (cr.trans read.short).le)
  have wu := le_self_add.trans room
  have ut := read.before.le.trans rt
  have ok (v) (h : v ∈ Set.Icc w u) := live v h.1 (h.2.trans_lt read.before)
  have member₀ := stillHere (R.run cnt start wu (ut.trans done) ok) early.1
  have contact : j.contact (site j y D i) D u := by
    rcases le_total u c with k|k
    · exact (arc u ⟨wu,k⟩).2
    exact R.pairHeld cnt start warm' k (ut.trans done)
      (fun z h => left _ ⟨h.1,h.2.trans ut⟩) ok met
  exact (R.young _ cnt u ⟨start.trans wu,ut.trans done⟩ member₀ read exit).2
    (R.shelter cnt sh ⟨wu,ut⟩ (start.trans wu) (ut.trans done)
      member₀ (left _ ⟨wu,ut⟩).2 contact)

end Zone

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

