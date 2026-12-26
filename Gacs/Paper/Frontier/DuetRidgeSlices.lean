module

public import Gacs.Paper.Frontier.DuetRidgeOld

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

theorem extend {h k n : ℕ} (near : Near j.s X x h) (step : Near j.s x y k)
    (room : h+k ≤ n) : Near j.s X y n := by
  obtain ⟨e,le,rfl⟩ := near
  obtain ⟨f,lf,rfl⟩ := step
  exact ⟨e+f,(abs_add_le e f).trans (by omega),by ring⟩

theorem inward {n : ℕ} (small : n ≤ 120) :
    Near j.s x ((ray j.s x D).place n) 120 := by
  refine ⟨n*sign D,?_,rfl⟩
  cases D <;> simp [sign] <;> omega

theorem sectionOf (c : Seventeen.Locus.Column j.A x a t)
    (first : a ≤ u) (last : q ≤ t) : Seventeen.Locus.Column j.A x u q :=
  {c with
    ready := c.ready.trans first
    check := fun _ e => c.check _ ⟨first.trans_lt e.1,e.2.trans last⟩,
    other := fun side _ e => c.other side _ ⟨first.trans e.1,e.2.trans last⟩}

/-- A competing origin could not have ended its old ballot on
any inward neighbour. It saw the same home address at the poll. -/
theorem rivalSlices (r : Patch (g:=g) j o X a w t)
    (near : Near j.s X x 500) (miss : O ≠ o) (outer : sector j.s O x D) :
    Slices j.A O x D w t := by
  intro u v early order done span
  have bound (i : ℕ) (small : i ≤ 120) :=
    extend (j:=j) (n:=700) near (inward (j:=j) (x:=x) (D:=D) small) (by decide)
  have past : a ≤ u := (le_self_add.trans r.start.le).trans early
  refine ⟨outer,order,span,?_,?_,?_⟩
  · intro k small
    exact sectionOf (j:=j) (r.sc _ (bound k small)).1 past done
  · intro k small τ date
    exact (r.sc _ (bound k small)).2.1 τ ⟨past.trans date.1,date.2.trans done⟩
  intro k small τ date y base stock
  apply miss
  exact base.symm.trans (oldHome r (bound k small)
    ⟨(early.trans le_self_add).trans date.1,date.2.trans done⟩ stock)

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

