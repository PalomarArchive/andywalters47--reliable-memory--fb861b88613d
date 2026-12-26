module

public import Gacs.Paper.Frontier.DuetMeterAt

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}

/-- Even with missing neighbours, arbitrary regrants and resets to
dormancy, the age of a member with this origin has paid its own cost
or inherited it from a genuinely earlier member. -/
theorem regrants : RegrantGoal := by
  intro g K a δ j o w h p watch i site t start cone
  have cap : ∃ n : ℕ, ⌊t⌋₊ ≤ n := ⟨_,le_rfl⟩
  obtain ⟨n,cap⟩ := cap
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n less =>
    let x := pitch j o i
    obtain ⟨v,vt,sw,same,last⟩ := Thirteen.latest j.ground.regular.right
      j.ground.regular.finite x t
    by_cases step : w < v
    · have paid : Meter (a:=a) j o i w v := by
        refine watch.meterAt site step (cone.earlier vt) sw ?_
        intro y lo hi k on inside
        obtain ⟨m,rfl⟩ := switches_integer j.gridline sw
        have mh : m ≤ n := le_trans (Nat.le_floor vt) cap
        exact less ⌊y⌋₊ (lt_of_lt_of_le ((Nat.floor_lt zero_le).mpr hi) mh) k on y lo inside le_rfl
      change Twelve.origin x (j.cell (j.h x t)).2.core.val.toHead = o ∧
        (j.cell (j.h x t)).2.kind = .member →
          w+((j.cell (j.h x t)).2.core.val.age.val:Time)*j.s.low ≤ t
      change j.h x t = j.h x v at same
      rw [same]
      exact fun h => (paid h).trans vt
    have held : j.h x t = j.h x w := by
      by_contra ne
      obtain ⟨r,wr,rt,atR⟩ := change_between j.ground.regular.right start ne
      exact step (wr.trans_le (last _ rt atR))
    intro cur
    have member : (j.data x w).kind = .member := by
      unfold Stage.data;rw [←held];exact cur.2
    exact ((watch.seed i site).2 member).elim

#print axioms regrants
end
end Gacs.Paper.Frontier.Cradle.Glass

