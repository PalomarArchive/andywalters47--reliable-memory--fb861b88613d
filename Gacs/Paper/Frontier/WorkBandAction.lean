module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandActual

/-! §19.5 → §20. A witnessed pass supplies all four interpreter
obligations for its computed response. Only its random coordinate
may be chosen separately. Reading that response at Finish is still
an explicit claim about the actual colony history. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


theorem meaning (z : Probe j) (cfg : compiled D.program z.f)
    (law : instruction D.program z.f) (clean : Ten.clean j.U.L z.out.input)
    (boot : z.starts) (steps : z.ticks) (paid : z.service)
    (response : j.U.L.det z.out.output = j.U.Tr z.out.input) : z.action := by
  have e : z.result = Nine.runRules D.program.rules z.f.params (argument z.f z.out.input) := by
    funext i
    have a := z.bit cfg boot steps paid i
    have u := Nine.interpret_strip ((Nine.computes_commutative ..).mpr cfg.1)
      (argument z.f z.out.input) z.f.time cfg.2 (z.sample 0) i
    have v := a.symm.trans u
    generalize Nine.runRules D.program.rules z.f.params (argument z.f z.out.input) i = q at *
    generalize z.result i = p at *
    cases p <;> cases q <;> first | rfl | contradiction
  rw [Probe.action,response,e]
  exact law _ clean

variable (goal : Goal)
    {j : Stage (Assembly.receiver.design goal) goal.val}

theorem work305 (g : Pass j o lo hi pivot r) (e : j.Task) (a : Ten.Input j.U.S) (coin : Bool)
    (c : g.Inside e) (data : Feeds j o lo hi r a) (clean : j.proper a) :
    let z := sample Assembly.receiver goal g e a (coin,j.U.Tr a)
    z.starts ∧ z.ticks ∧ z.service ∧ z.action := by
  intro z
  obtain ⟨l,t,s⟩ := computed Assembly.receiver goal g e a (coin,j.U.Tr a)
    (sized (Ribbon.receiver305 goal)) c data clean.2.1
  have cfg := Assembly.receiver.uniformAt goal j.n
  exact ⟨l,t,s,meaning z cfg.1 cfg.2 clean.1 l t s rfl⟩

end
end Gacs.Paper.Frontier.WorkBand
