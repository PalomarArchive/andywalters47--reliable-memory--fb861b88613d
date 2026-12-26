module

public import Gacs.Paper.Frontier.WorkBandPanel

/-! §§9,19.6. The 18 bits stored separately from high utility
have exactly the same one-step law on positive floors. Projecting
the literal itself is essential here, since a high-field write alone
says nothing about these bits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

namespace Ballots
open Caller
variable {l : Eval.Lane}

theorem upperPanel {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live)
    (r : Fin 3) (l : Eval.Lane) :
    held P (n+1) z r l =
      Eval.keep Uniform.device Tips (Caller.upper P n i).blur (r,l) := by
  let x := Caller.upper P n i
  have present : (Template.next x).kind ≠ .vac := by
    erw [Caller.headReturned same step,p.chosen] at occupied
    exact occupied.1
  have proper : Eval.Proper Uniform.device (Eval.Buffer Tips) x :=
    ⟨Caller.upper_clean step.1,present,Caller.priorCell step occupied,reservedTape _ le_rfl⟩
  change (Eval.projection Uniform.device (α := Eval.Buffer Tips) (t:=P.lev n)
    (u:=P.slots n) z.2).2.1 (r,l) = _
  rw [Caller.upperRow same step]
  exact congrFun (Eval.panel_step Uniform.device (extra m) (feeder (m:=m)) (spare v) x proper) (r,l)

theorem captures (i : Ten.Input (P.floor (n+1)).S) (r : Fin 3) :
    (command P (n+1) i.center).capture r.val = true ↔
    Eval.collect (Caller.upper P n i).blur r := by
  rw [command,Live.Clock.capture,Live.clock,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,decide_eq_true_eq,and_assoc]
  rfl

theorem higher {i : Ten.Input (P.floor (n+1)).S} {z : (P.floor (n+1)).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor (n+1)).L (P.floor (n+1)).Tr i z)
    (occupied : (P.cell (n+1) z).2.kind.live) :
    move P (n+1) i z := by
  intro r l seen
  rw [upperPanel same step occupied,Eval.keep]
  by_cases on : (command P (n+1) i.center).capture r.val = true
  · rw [ite_eq_left on,ite_eq_left ((captures i r).mp on),Eval.relay,copy]
    change (if position P (n+1) i.center = (Eval.target (P.lev (n+1)) l:ℤ) then _
      else if position P (n+1) i.center < (Eval.target (P.lev (n+1)) l:ℤ) then _ else _) = _
    split
    · rfl
    rename_i ne
    unfold shield at seen
    unfold heading at seen ⊢
    split
    · rename_i h
      rw [decide_eq_true h] at seen ⊢
      obtain ⟨c,mask⟩ := Caller.upper_member i true (seen ne)
      unfold Eval.panel Eval.rest Eval.oldTrack Table.atPort Table.data
      simp only [Table.body,mask];rfl
    rename_i h
    rw [decide_eq_false h] at seen ⊢
    obtain ⟨c,mask⟩ := Caller.upper_member i false (seen ne)
    unfold Eval.panel Eval.rest Eval.oldTrack Table.atPort Table.data
    simp only [Table.body,mask];rfl
  rw [ite_eq_right on,ite_eq_right (mt (captures i r).mpr on)]
  rfl

theorem actual {i : Ten.Input (P.floor n).S} {z : (P.floor n).S}
    (same : P.program.rules = (machine v).rules Template.calls)
    (step : Ten.produced (P.floor n).L (P.floor n).Tr i z)
    (occupied : (P.cell n z).2.kind.live) :
    move P n i z := by
  cases n with
  | zero => exact bottom step
  | succ n => exact higher same step occupied

end Ballots
end
end Gacs.Paper.Frontier.WorkBand
