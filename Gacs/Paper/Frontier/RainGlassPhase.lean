module

public import Gacs.Paper.Frontier.RainGlassOperand

/-! Every register equals its specified gate output at the next entrance, despite repeated calls. -/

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

theorem phase : PhaseGoal := by
  intro g K a δ j o b u v₀ row l sync z size i site k _
  rw [Nat.zero_add]
  change i < j.s.Q at site
  let age := edgeAge j.s l z
  let old := board (a:=a) j o u v₀ l z
  let new := board (a:=a) j o u v₀ l (z+1)
  let source := Parity.source (Ballot.focus old) i
  let op := (Ballot.gate j.s l z i).action k
  change Ballot.focus new i k = actBit source (Ballot.focus old i k) op
  have paid := Pulse.header (s:=j.s) a.scale (Ballot.bankLimit l)
  have safe := Pulse.dedicated paid.toDedicated z
  by_cases no : ¬own k
  · have h : op = .keep := by by_contra h;exact no (((safe i site).2 k h).1)
    simp only [h,actBit,Ballot.focus,ite_eq_right no]
  have ok := of_not_not no
  have price := fee j.s l a.scale
  have born := podium (a:=a) row site size.le
  have exit := podium (a:=a) row site (show z+1 ≤ (Ballot.plan j.s l).duration from size)
  have nextAge : Rain.turn j.s l + (2*j.s.Q+3*(z+1)) = age+3 := by
    unfold age edgeAge;omega
  rw [nextAge] at exit
  obtain ⟨base,max⟩ := extent j.s l
  simp only [Ballot.focus,ite_eq_left ok]
  by_cases h : op = .keep
  · rw [h,actBit]
    have overlap := atOrBefore born ⟨exit.1.le,exit.2.1⟩ (by rw [exit.2.2.1]; unfold age edgeAge;omega)
    exact preserve a j row i site _ _ born.1.le overlap exit.2.1
      (base.trans ((Nat.le_add_right _ _).trans born.2.2.1.ge))
      (fun m => m k = old i k) rfl (by
        intro q w start after fin act prev
        have lower := born.2.2.1.ge.trans (minAge (a:=a) row site born.1.le after
          (fin.trans exit.2.1) act)
        have upper := exit.2.2.2 q ⟨start,act.before.trans_le fin⟩
        unfold op at h
        rw [ticket (a:=a) row site size ok start (fin.trans exit.2.1) act lower upper,h,actBit,ite_self]
        exact prev)
  have start : Rain.base j.s < age + 2 := by unfold age edgeAge;omega
  have cap : age + 2 ≤ Rain.base j.s + 1600*j.s.Q := by unfold age edgeAge;omega
  obtain ⟨hit,q,started,read,ageq⟩ := cut a j row i site (age+2) start cap
  have yes : tickAt j (pitch j o i) q = edgeAge j.s l z + 1 := by change _ = age+1;omega
  have initial :
      tapeAt (a:=a) j o i (face (a:=a) j o u v₀ i (age+2)) k =
        actBit source (old i k) op := by
    rw [ticket (a:=a) row site size ok started.le hit.2.1 read
      (by rw [yes];omega) (by rw [yes];omega),ite_eq_left yes]
    exact Pulse.depends ((safe i site).2 k h).2 h (operand (a:=a) row sync site size started.le hit.2.1 read yes) _ _
  have overlap := atOrBefore hit ⟨exit.1.le,exit.2.1⟩ (by rw [exit.2.2.1];omega)
  exact preserve a j row i site _ _ hit.1.le overlap exit.2.1 (start.le.trans hit.2.2.1.ge)
    (fun m => m k = actBit source (old i k) op) initial (by
      intro q w init after fin act prev
      have lower := hit.2.2.1.ge.trans (minAge (a:=a) row site hit.1.le after
        (fin.trans exit.2.1) act)
      have upper := exit.2.2.2 q ⟨init,act.before.trans_le fin⟩
      rw [ticket (a:=a) row site size ok init (fin.trans exit.2.1) act
        (by change age ≤ _;omega) upper,ite_eq_right (by change _ ≠ age+1;omega)]
      exact prev)

end
end Gacs.Paper.Frontier.Cradle.Glass



