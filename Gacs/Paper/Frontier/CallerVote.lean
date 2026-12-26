module

public import Gacs.Paper.Frontier.GlassRetirement
public import Gacs.Paper.Frontier.Deployed
public import Gacs.Paper.Uniform.LiveReaderLiteral
public import Gacs.Paper.Uniform.LiveCmdUnit

/-! §§19.5–7. The previous scalar panel and control decision are read at the same physical site, with separate decoding at the base. At every level the final vote reads all three old banks, regardless of the adjacent views. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


/-- The same reader for any old letter, including words outside the bottom code.
The artificial bad flag supplies no live registers. -/
def bank (P : Tower) : ∀ n, (P.floor n).S → Memory
  | 0,z => if z.2 then {} else Physical.memory (siteLetter P.low z.1).2
  | n+1,z =>
    (current (Turn.Powered.view (s:=P.lev n) (a:=P.slots n) (fun _ => z) 0)).old

theorem narrow (z : (P.floor n).S) :
    (bank P n z).narrow = (Ribbon.atSite P n z).narrow := by
  cases n with
  | zero =>
    rw [bank,Ribbon.atSite]
    split <;> rfl
  | succ n => rfl

def result (s : Level) (d : Control.D s) (b : Memory) :=
  if d.core.val.age.val+1 = s.process then Live.decision b.votes else d.result

def carried (P : Tower) (n : ℕ) (old new : (P.floor n).S) :=
  (P.cell n new).2.result = result (P.lev n) (P.cell n old).2 (bank P n old)

theorem raw (s : Level) (k : ℕ) (p : Plan) (cfg : Live.Config)
    (q : Ten.Input (Live.Cell s k)) (a : (Live.switchWith p.codec cfg q).control.kind ≠ .vac) :
    (Live.switchWith p.codec cfg q).control.result = result s q.center.raw.2 q.center.scalar := by
  let b := Live.switchWith p.codec cfg q
  let w := Control.step s (ports q Live.Cell.raw)
  have eq : b.control = Control.put w b.effect.vote := rfl
  have g : w.kind ≠ .vac := by change b.control.kind ≠ .vac at a;rw [eq,Control.put_kind] at a;exact a
  change b.control.result = _
  rw [eq,Control.put_result _ _ g]
  change (if decide (q.center.raw.2.core.val.age.val+1 = s.process) then
      Live.decision q.center.scalar.votes else q.center.raw.2.result) = _
  simp only [result,decide_eq_true_eq]

theorem literal (v : Literal p m) (x : Sample) (clean : Table.clean x)
    (a : (Table.output (machine v) x).1.kind ≠ .vac) :
    (Table.output (machine v) x).1.result = result x.s x.old.center.2 (current x).old := by
  have eq : (Table.output (machine v) x).1 = (p.call x.blur).control :=
    v.control (extra m) (suffix m) x clean
  rw [eq] at a ⊢
  exact raw x.s _ p _ (input x.blur) a


end
end Gacs.Paper.Frontier.Caller
