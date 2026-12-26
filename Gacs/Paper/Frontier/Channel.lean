module

public import Gacs.Paper.Frontier.Attach
public import Gacs.Paper.Uniform.EvalPlaces

/-! An actual reader on the same control cells. The error-correcting packet layouts and their wiring remain choices. The program never receives the history as an argument. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

/-- Two physical reads of a single lower block, interpreted as
the utility projection and the payload projections. Decoding
produces either a vacancy or an occupied upper word. -/
structure Wires (p : Tower) (n : ℕ) where
  header : Packet (p.lev n) (p.floor n).S
  payload : Fin (p.lev n).next.P → Packet (p.lev n) (p.floor n).S
  combine : header.Data → (∀ j, (payload j).Data) →
    Option (Bool × Pad (p.lev (n+1)) (p.aux n))
  hue : header.Data → Bool
  random : header.Data → Bool
  store : Bool → header.Data → header.Data

namespace Wires
variable {p : Tower} {n : ℕ} (l : Wires p n)

def join (a : l.header.Data) (b : ∀ j, (l.payload j).Data) :
    Upper.Letter (p.lev (n+1)) (p.aux n) :=
  match l.combine a b with
  | none => Upper.vacancy _ _
  | some (coin,c₀,tape) => (coin,c₀.val,tape)

/-- The color of the cell which carries the color bit of the word. -/
def rowHue (w : Block (p.floor n).S (p.lev n).Q) : Bool :=
  if h : Uniform.Template.Eval.place (p.lev n).next .ink < (p.lev n).Q then (p.cell n (w ⟨_,h⟩)).2.core.val.color else false

def tracks : Tracks (p.lev n) (p.floor n).S (p.floor (n+1)) where
  util := l.header
  pay := l.payload
  pack := l.join
  clean a b := by
    change l.join a b ∉ (Upper.alphabet _ _).bad
    unfold join
    cases l.combine a b with
    | none => exact fun g => g.2 rfl
    | some data => exact fun g => data.2.1.property g.1
  vacancy := fun g => g.2 rfl
  fault := (true,Control.blankData _,fun _ => false)
  damaged := ⟨rfl,fun e => Bool.noConfusion (congrArg Prod.fst e)⟩
  hue := rowHue
  paint := Upper.stain
  painted_present c z := not_congr (Eq.congr (Upper.stain_kind c z) rfl)
  painted_clean c _ h := Upper.stain_clean c h
  painted_vacancy _ := Upper.stain_vac rfl
  painted_rand c z := Upper.stain_rand c z

def reader : Reader (p.lev n) (p.floor n) (p.floor (n+1)) where
  state z := (Control.actor (p.cell n z)).toCell
  tracks := l.tracks

def flags : Controls l.reader where
  actor z := Control.actor (p.cell n z)
  observed _ := rfl
  wait z := (p.cell n z).2.marchWait
  call := Control.nongerm

/-- This projection has one clean vacancy, so §20 does
not have to assume the reader's standard form. -/
theorem standard : Twenty.standard l.reader := by
  intro a b blank
  change ¬¬(l.join a b).2.1.kind = .vac at blank
  change l.join a b = Upper.vacancy _ _
  unfold join at blank ⊢
  cases h : l.combine a b with
  | none => rfl
  | some data => rw [h] at blank; exact (blank data.2.1.property).elim

end Wires

/-- The encoding data for each adjacent pair. The design can
depend on the requested exponent, never on the input bit,
noise table, path or query time. -/
structure Design extends Tower where
  wire : ∀ n, Wires toTower n

namespace Design
variable (p : Design)

def qread : Scheme p.base where
  levels := p.levels
  read n := (p.wire n).reader

abbrev orbit := scheme p.qread
abbrev reader (n : ℕ) := p.qread.read n
abbrev flags (n : ℕ) := (p.wire n).flags
abbrev history (n : ℕ) (w : Sample p.base) := hist p.orbit n w
abbrev M {d : ℝ} (m : Trial p.base d) (n : ℕ) := rob p.orbit m n

def germ (n : ℕ) : Lift21.Fields p.orbit n := fun v => (p.cell n v).2.sprout

end Design

end
end Gacs.Paper.Frontier
