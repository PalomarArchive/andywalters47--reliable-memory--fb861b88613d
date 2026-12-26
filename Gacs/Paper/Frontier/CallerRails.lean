module

public import Gacs.Paper.Frontier.CallerHold

/-! §19.12 on positive simulated levels. Reconstitute the actual high register through the interpreted local rule, including the zero-width causal factor. This works on every legal call with live output, irrespective of both neighbor ages or stationarity of the work registers. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


variable (same : P.program.rules = (machine v).rules Template.calls)
    {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
include same step

theorem headReturned :
    (P.cell (n+1) z).2 = (p.call (upper P n i).blur).control :=
  (congrArg Prod.fst (upperRow same step)).trans
    (v.control (extra m) (suffix m) (upper P n i) (upper_clean step.1))

include occupied

theorem registered (shape : Shape m (upper P n i)) :
    Desk.Returned (bank P (n+1) z) (p.call (upper P n i).blur).effect.mail := by
  let q := upper P n i
  let g : Boot.Ports q := ⟨z.1,fun _ => z,fun _ => true⟩
  have h : (Template.next q).kind ≠ .vac := by
    erw [headReturned same step,p.chosen] at occupied
    exact occupied.1
  have e : (z.1,Table.output (machine v) q) = z := Prod.ext rfl (upperRow same step).symm
  have obs : Boot.observe (machine v) q g =
      Turn.Powered.view (s:=P.lev n) (a:=P.slots n) (fun _ => z) 0 := by
    unfold Boot.observe g
    dsimp only
    rw [e]
    rfl
  have b := Desk.registers v q g shape (upper_clean step.1) h (Caller.priorCell step occupied) le_rfl
  rw [obs] at b
  exact b

theorem upperRails (mode : p.mode = .guarded) (fee : calendarFee p.setup ≤ P.plan.R) (shape : Shape m (upper P n i)) :
    controls P (n+1) i.center z := by
  have b := registered same step occupied shape
  rw [controls,headReturned same step]
  exact Live.Caller.writes (p.cfg (P.lev (n+1))) p.codec (input (upper P n i).blur) mode fee b.narrow


end
end Gacs.Paper.Frontier.Caller

