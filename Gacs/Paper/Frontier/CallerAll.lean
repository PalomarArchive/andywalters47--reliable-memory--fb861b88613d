module

public import Gacs.Paper.Frontier.CallerRails
public import Gacs.Paper.Uniform.LiveReaderLiteral

/-! §19.12. Every legal switch to a live cell of the installed machine has the same scalar Finish rule. The price and serialization come from the deployed all-level proof. No synchrony, prior encoding or correct vote premise. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


open Live.Parity
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

theorem runs {i : Ten.Input (a.frame.floor n).S} {z : (a.frame.floor n).S}
    (act : Ten.produced (a.frame.floor n).L (a.frame.floor n).Tr i z)
    (occupied : (a.frame.cell n z).2.kind.live) :
    controls a.frame n i.center z := by
  let q : Wave.Triple (a.frame.lev 0) :=
    ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
  have fee := (a.funded 0 q).ready
  cases n with
  | zero => exact baseRails act rfl fee
  | succ n =>
    let arg : Wave.Triple (a.frame.lev n) :=
      ⟨Upper.vacancy _ _,fun _ => Upper.vacancy _ _,fun _ => false⟩
    have h := a.funded n arg
    exact upperRails (v:=Live.Recover.Receiver.literal 305 128) rfl act occupied rfl fee (h.shape _ rfl)

theorem rails {x y : j.L.S}
    (act : Ten.allowed j.M.L j.M.Tr x y)
    (occupied : (j.cell y).2.kind.live) :
    Live.Caller.Rails j.s (j.cell x).2 (j.cell y).2
      (bank a.frame j.n x).narrow (bank a.frame j.n y).narrow := by
  obtain ⟨i,rfl,q⟩ := act
  exact runs (n:=j.n) a q occupied

theorem loaded {x y : j.L.S}
    (act : Ten.allowed j.M.L j.M.Tr x y)
    (member : (j.cell x).2.kind = .member)
    (kept : (j.cell y).2.kind = .member)
    (cold : (j.cell x).2.core.val.frozen.val = 0)
    (last : (j.cell x).2.core.val.age.val = j.s.U-1)
    (zero : (j.cell y).2.core.val.age.val = 0) (b : Bool) :
    (bank a.frame j.n y).narrow (Slot.box Slot.util b) =
      (bank a.frame j.n x).narrow (Slot.box Slot.hold b) :=
  (rails a j act (by rw [kept];decide)).reset member kept cold last zero b


end
end Gacs.Paper.Frontier.Caller

