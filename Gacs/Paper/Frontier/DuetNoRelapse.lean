module

public import Gacs.Paper.Frontier.DuetNewPass
public import Gacs.Paper.Frontier.DuetOldSurvey15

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

/-- A later old home nonmember would force a second, later
empty interval. This uses the real terminal member and the
backwards survey on the whole row. -/
theorem noRelapse : NoRelapse := by
  intro g j o x y b t dry terminal last z v early done base old
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at early
  change b+1200*M ≤ v at early
  obtain ⟨a,aa⟩ := exists_add_of_le (show 1190*M ≤ v by
    rify at early high wide ⊢;linarith only [early,high,wide,NNReal.coe_nonneg b])
  let w := a+2*j.s.high
  let u := w+600*M
  have floor : 2*j.s.high ≤ a := by
    rify at early high wide aa ⊢;linarith only [early,high,wide,aa,NNReal.coe_nonneg b]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*M
    rify at aa high wide ⊢;linarith only [aa,high,wide]
  have bw : b < w := by
    unfold w
    rify at aa early wide high ⊢;linarith only [aa,early,wide,high]
  have sw : a+j.s.high < w := by
    unfold w
    rify at high ⊢;linarith only [high]
  have pay : u+oldLag j.s j.s.Q ≤ v := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold u w
    rify at wide high aa ⊢;linarith only [wide,high,aa]
  have endAt : w ≤ t := le_self_add.trans ((le_self_add.trans pay).trans done)
  have scan : Survey j o a v := fun i site => ⟨dry _ done i site,floor,span⟩
  have sheet := oldSurvey j (Ridge.Sprout.funds j) scan base old le_rfl (sw.trans_le le_self_add) pay
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot active
    rw [mul_assoc] at hi
    exact ((sheet i on).1 _ (sw.trans_le lo) hi).1.former active.2
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  exact (bw.trans_le st).not_ge (last.2.2 Y n finish act)

#print axioms latest
#print axioms newPass
#print axioms noRelapse

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

