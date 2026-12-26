module

public import Gacs.Paper.Frontier.RainGlassStill

/-! The staggered physical operands equal the mathematical source plane on all stable input registers. -/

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

theorem operand (row : Studio j o u v₀ b) (sync : fine (a:=a) j o u v₀ l) (site : i < j.s.Q)
    (lim : z < (Ballot.plan j.s l).duration)
    (start : u ≤ q) (stop : t ≤ v₀) (event : PhysicalRead j.A (pitch j o i) q t)
    (live : tickAt j (pitch j o i) q = edgeAge j.s l z + 1)
    (r : Ref) (st : Pulse.stable j.s.Q i (Ballot.gate j.s l z) r) :
    Live.Caller.PulseIO.operand (eye a j o i q) r =
      Parity.source (Ballot.focus (board (a:=a) j o u v₀ l z)) i r := by
  obtain ⟨ok,pos,bound,off⟩ := st
  have valid : q ∈ Set.Icc u v₀ := ⟨start,event.before.le.trans stop⟩
  have price := fee j.s l a.scale
  have due : tickAt j (pitch j o i) q = Rain.turn j.s l + (2*j.s.Q+3*z+1) := by
    rw [live,edgeAge,Nat.add_assoc]
  have budget : 2*j.s.Q+3*z+1 < 512*j.s.Q := by omega
  rw [Pulse.addresses (x:=fun _ => Ballot.focus (board (a:=a) j o u v₀ l z)) (t:=0)]
  simp only [Ballot.focus,ite_eq_left ok]
  cases side : r.1 with
  | none =>
    have old := (fire a j row i site q t start stop event l _ budget due).2.1
    rw [Live.Caller.PulseIO.ground _ ok side,old]
    have e : Pulse.cell i r = i := by simp [Pulse.cell,side]
    rw [e] at off ⊢
    exact still a j row l z lim i site _ ok off _ valid (by omega) (by omega)
  | some d =>
    have e : Pulse.cell i r = if d then i+1 else i-1 := by cases d <;> simp [Pulse.cell,side]
    rw [e] at bound off ⊢
    have good : d = false → 0 < i := fun f => pos (by rw [side,f])
    obtain ⟨vis,eq⟩ := peers a j row site valid d good bound
    obtain ⟨lo,hi⟩ := sync i site q valid _ budget due d good bound
    rw [Live.Caller.PulseIO.side _ ok side vis,eq]
    exact still a j row l z lim _ bound _ ok off _ valid (by unfold edgeAge;omega) (by unfold edgeAge;omega)

end
end Gacs.Paper.Frontier.Cradle.Glass

