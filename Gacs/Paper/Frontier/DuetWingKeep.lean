module

public import Gacs.Paper.Frontier.DuetWingReach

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

open WorkBand.Cycle.Shelter.Duet
namespace Wing
open SelfOrg Control FirstHue Seventeen
variable {panel : Fin 3}
def OrderGoal (panel : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Band j o u v₀ b panel → ∀ i < j.s.Q, ∀ q t, u ≤ q → q ≤ t → t ≤ v₀ →
    tickAt j (pitch j o i) q ≤ tickAt j (pitch j o i) t

/-- To preserve a tape assertion while an age interval runs, only
the physical writes matter. All ignored calls and dwell times vanish. -/
def PreserveGoal (panel : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    Band j o u v₀ b panel → ∀ i < j.s.Q, ∀ q t, u ≤ q → q ≤ t → t ≤ v₀ →
    Rain.turn j.s panel ≤ tickAt j (pitch j o i) q →
    ∀ P : Thread → Prop, P (tapeAt (a:=a) j o i q) →
    (∀ v w, u ≤ v → q < w → w ≤ t → PhysicalRead j.A (pitch j o i) v w →
      P (tapeAt (a:=a) j o i v) → P (tapeAt (a:=a) j o i w)) →
    P (tapeAt (a:=a) j o i t)

theorem rawOrder (row : Band j o u v₀ b panel) (site : i < j.s.Q) (begin₀ : u ≤ q)
    (l : q ≤ t) (endAt : t ≤ v₀) :
    posAge j (pitch j o i) q ≤ posAge j (pitch j o i) t := by
  let y := pitch j o i
  by_contra bad
  obtain ⟨z,after,limit,fired,lost,kept⟩ := Seventeen.firstExit
    (x:=y) (P:=fun w => posAge j y q ≤ (j.cell w).2.core.val.age.val)
    j.ground.regular.right j.ground.regular.finite l le_rfl bad
  obtain ⟨w,act,step,_,_⟩ :=
    read j row site z ⟨begin₀.trans_lt after,limit.trans endAt⟩ fired
  apply lost
  have old : posAge j y q ≤ posAge j y w := by
    rcases le_total q w with yes|no
    · exact kept _ yes act.before
    exact le_of_eq (congrArg (fun w => (j.cell w).2.core.val.age.val) (act.held _ no after))
  exact old.trans step

theorem ordered : OrderGoal panel := by
  intro g K a δ j o b u v₀ row i site q t begin₀ l endAt
  have h := rawOrder (a:=a) row site begin₀ l endAt
  unfold tickAt Rain.clock
  omega

theorem minAge (row : Band j o u v₀ b panel) (site : i < j.s.Q)
    (begin₀ : u ≤ q) {v : Time} (after : q < w) (endAt : w ≤ v₀)
    (act : PhysicalRead j.A (pitch j o i) v w) :
    tickAt j (pitch j o i) q ≤ tickAt j (pitch j o i) v := by
  rcases le_total q v with l|l
  · exact ordered a j row i site q v begin₀ l (act.before.le.trans endAt)
  exact le_of_eq (congrArg (fun w => Rain.clock j.s (j.cell w).2.core.val.age.val) (act.held _ l after))

theorem preserve : PreserveGoal panel := by
  intro g K a δ j o b u v₀ row i site q t begin₀ l endAt high P init keep
  let y := pitch j o i
  by_contra bad
  obtain ⟨z,after,limit,fired,lost,kept⟩ := Seventeen.firstExit
    (x:=y) (P:=fun w => P (Caller.bank a.frame j.n w).narrow)
    j.ground.regular.right j.ground.regular.finite l init bad
  obtain ⟨w,act,_,_,inside⟩ :=
    read j row site z ⟨begin₀.trans_lt after,limit.trans endAt⟩ fired
  have old := minAge (a:=a) row site begin₀ after (limit.trans endAt) act
  apply lost
  have late : WorkBand.Cycle.Shelter.Duet.launch j.s panel ≤ posAge j (pitch j o i) w := by
    have g := high.trans old
    unfold tickAt Rain.clock Rain.turn Rain.width at g
    unfold WorkBand.Cycle.Shelter.Duet.launch
    omega
  apply keep w z (inside late).le after limit act
  rcases le_total q w with yes|no
  · exact kept _ yes act.before
  have same : j.h y q = j.h y w := act.held _ no after
  unfold tapeAt at *
  unfold y at same
  rwa [←same]

theorem earlier (row : Band j o u v₀ b panel) (site : i < j.s.Q)
    (edge : Enter (a:=a) j o u v₀ i k w) (here : t ∈ Set.Icc u v₀)
    (past : tickAt j (pitch j o i) t < k) : t < w := by
  by_contra! h
  have e := ordered a j row i site w t edge.1.le h here.2
  rw [edge.2.2.1] at e
  exact past.not_ge e


end Wing
end
end Gacs.Paper.Frontier.Cradle.Glass

