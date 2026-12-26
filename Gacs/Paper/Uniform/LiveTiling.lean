module

public import Gacs.Paper.Uniform.LiveVoteSweep
public import Gacs.Paper.Uniform.LivePhase

/-! §19.5 on one full tiled trajectory of the actual
uniform rule. The initial color, arbitrary old utility
and packet bits, and all new random bits are explicit.
Each root is a true physical colony boundary. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

/-- Actual controls on the cut. The caller supplies their complete values, including
the old result, plus the wave properties at their absolute phase. -/
structure Saved (s : Level) (paint : Bool) where
  period : ℕ
  row : ℤ → Control.D s.next
  aligned : ∀ x, Turn.Cycling paint (Turn.seat s.next x) (epoch s.next period) (row x)

structure Tape (s : Level) (n : ℕ) where
  paint : Bool
  old : ℤ → Word n
  coins : ℕ → ℤ → Bool
  saved : Option (Saved s paint) := none

abbrev Seed (s : Level) := Tape s (Upper.aux s (slots Access.fixed s))

namespace Seed
variable {p : Plan} {m : ℕ} (v : Literal p m) {s : Level} (d : Seed s)

def period := (d.saved.map Saved.period).getD 0
def base := epoch s.next d.period

def initialRow : Turn.Powered.Line s (slots Access.fixed s) :=
  fun x => (d.coins 0 x, (d.saved.map (fun c => c.row x)).getD (Turn.tiled s.next d.paint x).2, d.old x)

def line (t : ℕ) : Turn.Powered.Line s (slots Access.fixed s) :=
  Turn.Powered.run (machine v) d.initialRow (fun i => d.coins (i+1)) t

theorem coldLine (zero : d.saved = none) : d.line v =
    Turn.Powered.line (extra m) (suffix m) v.spare d.paint d.old d.coins := by
  have e : d.initialRow = Turn.Powered.start d.paint d.old (d.coins 0) := by
    unfold initialRow;rw [zero];rfl
  unfold line Turn.Powered.line;rw [e];rfl

theorem initialSound : Turn.Powered.Sound d.paint (d.line v 0) d.base := by
  refine ⟨?_,fun x h => False.elim (preProcess d.period (Turn.inside s.next x)
    (t:=0) (by have := stages s.next;omega) h)⟩
  intro x
  change Turn.Cycling d.paint (Turn.seat s.next x) (epoch s.next d.period)
    ((d.saved.map (fun c => c.row x)).getD (Turn.tiled s.next d.paint x).2)
  unfold period
  cases d.saved with
  | none => exact Turn.tiled_start s.next d.paint x
  | some w => exact w.aligned x

theorem initialClock {t : ℕ} (h : t ≤ 132*s.next.process) :
    Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) (d.base+t) := by
  induction t with
  | zero => exact (d.initialSound v).clock
  | succ t ih =>
    have a : Turn.Powered.Sound d.paint (d.line v t) (d.base+t) :=
      ⟨ih (by omega),fun x e => (preProcess d.period (Turn.inside s.next x) (t:=t) h e).elim⟩
    exact a.next_row (machine v) (d.coins (t+1))

theorem earlyCold (zero : d.base = 0) {t : ℕ} (h : t ≤ 132*s.next.process) :
    Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t := by
  have f := d.initialClock v h
  rw [zero,zero_add] at f
  exact f

theorem initial {t : ℕ} (h : t ≤ 132*s.next.process) (lo : 65*s.next.Q ≤ t) :
    Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t := by
  intro x
  have e := phased (Turn.inside s.next x) d.period lo
  have c := d.initialClock v h x
  exact ⟨c.here,c.site,c.age.trans e.1,c.live,c.bit,c.cold,c.phase.trans e.2,
      fun j => (c.deep j).mono (Nat.succ_le_succ (Nat.le_add_left _ _)),c.awake⟩

def site (x : ℤ) (t : ℕ) (i : ℤ) := Turn.Powered.view (d.line v t) (x+i)

theorem previous (x : ℤ) (t : ℕ) (i : ℤ) :
    ∃ g, d.site v x (t+1) i = Boot.observe (machine v) (d.site v x t i) g := by
  let y := d.site v x (t+1) i
  refine ⟨⟨y.data.center.1,y.data.side,y.data.adjacent⟩,?_⟩
  rfl

variable {v d} {t η : ℕ} (clock : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) η)
  {x : ℤ} (root : Turn.seat s.next x = 0) {i : ℤ} (a : inside s.next i)

include root a in
theorem position : Turn.seat s.next (x+i) = i := by
  rw [Turn.seat,Int.add_emod,show x % (s.next.Q:ℤ) = 0 from root,
    zero_add,Int.emod_emod,Int.emod_eq_of_lt a.1 a.2]

include clock
theorem member (x i : ℤ) : (d.site v x t i).data.center.2.1.kind = .member :=
  (clock _).here

theorem clean (x i : ℤ) : Table.clean (d.site v x t i) := by
  have g (k : ℤ) : (d.line v t k).2.1.kind ≠ .vac := by
    have y : (d.line v t k).2.1.kind = .member := (clock k).here
    rw [y]; decide
  exact ⟨fun h => g _ h.1,fun _ h => g _ h.1⟩

theorem seen (x i : ℤ) (j : Bool) :
    (d.site v x t i).blur.data.side j = (d.site v x t i).data.side j := by
  have m : ((d.site v x t i).data.side j).2.1.kind = .member := (clock _).here
  apply ite_eq_left
  change ((d.site v x t i).data.side j).2.1.kind ≠ .vac ∧
    ((d.site v x t i).data.side j).2.1.kind ≠ .latent
  rw [m]
  decide

theorem coupled (x i : ℤ) : coupling (d.site v x t i) (d.site v x t) i := by
  have same (j : Bool) :
      (d.site v x t i).blur.data.side j = (d.site v x t (i+sign j)).data.center := by
    rw [seen clock]
    change d.line v t (x+i+sign j) = d.line v t (x+(i+sign j))
    rw [add_assoc]
  constructor
  · change Nat.ofBits ((((slots Access.fixed s).bus s).utilityOfAux) ((d.site v x t i).blur.data.side false).2.2) = _
    rw [same]; rfl
  change Nat.ofBits ((((slots Access.fixed s).bus s).utilityOfAux) ((d.site v x t i).blur.data.side true).2.2) = _
  rw [same]; rfl

include root a in
theorem located :
    Eval.address (d.site v x t i).blur = i ∧
    Eval.age (d.site v x t i).blur = count s.next i η % s.next.U := by
  have q := clock (x+i)
  rw [position root a] at q
  exact ⟨q.site,q.age⟩

end Seed
end
end Gacs.Paper.Uniform.Live.Desk.Wave


