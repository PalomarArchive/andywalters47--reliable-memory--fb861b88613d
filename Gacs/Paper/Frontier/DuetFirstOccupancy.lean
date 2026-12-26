module

public import Gacs.Paper.Frontier.DuetFirstHeld

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

theorem firstOccupancy : FirstOccupancy := by
  intro g j o v t d eval birth vt printed
  by_contra neq
  have vt' := lt_of_le_of_ne vt neq
  obtain ⟨a,at',absent⟩ := birth.2.2.2.2.1
  obtain ⟨q,early,qt⟩ := exists_between (max_lt at' vt')
  let p := Assembly.receiver.design g
  let k := j.riseAfter (Stage.upReliable Assembly.receiver g j eval)
  have checks : ∀ u ≤ q, Fourteen.guard k.M k.h o u true := by
    intro u h w l _
    apply birth.2.1 w (l.trans (h.trans qt.le))
    exact birth.1.trans (le_add_self.trans (add_le_add_right
      (by rw [two_mul];exact le_self_add) _))
  have fresh : Control.firstRead (k.data o v) := by
    change Control.firstRead (p.cell (j.n+1) (decoded j.r j.h o v)).2
    exact (congrArg (fun z : j.U.S => Control.firstRead (p.cell (j.n+1) z).2)
      printed).mpr (Ignition.fresh _)
  have held := firstHeld k ((le_max_right _ _).trans early.le) (qt.le.trans birth.1) checks fresh
  change j.U.L.present (decoded j.r j.h o q) at held
  exact ((congrArg j.U.L.present (absent q ((le_max_left _ _).trans_lt early) qt)).mp held)
    j.U.L.vacancy.empty

/-- A genuine captured structural snapshot whose digits are all there
is the upper word at that very time. -/
theorem seenLetters (eval : Stage.evaluated Assembly.receiver g j)
    (birth : j.startCapture o t) (vt : v ≤ t) (snap : captures j.r j.h o v)
    (ink : Letters (g:=g) j o v dye scar) : v = t := by
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular eval.exchange
  have guard : Twenty.guarded j.r j.h o 0 true := birth.2.1 0 zero_le
    (birth.1.trans (by rw [zero_add,two_mul];exact le_self_add))
  have short : v < v+Nineteen.lookback j.s :=
    lt_add_of_pos_right _ (by
      have size := (Eleven.lengths j.s.plan j.s.n).2.2.2.1
      have hi := (Eleven.scales_pos j.s.plan.large j.s.n).2.2
      unfold Nineteen.lookback Level.Q
      positivity)
  obtain ⟨un,pass⟩ := Twenty.read_prior j.r j.h safe guard zero_le
    (vt.trans (birth.1.trans (by rw [zero_add,two_mul];exact le_self_add))) v le_rfl short
  have last : Nineteen.last j.r j.h o v v :=
    ⟨le_rfl,short,snap.1,fun _ l r => (l.not_ge r).elim⟩
  exact firstOccupancy eval birth vt ((Nineteen.at_last j.r j.h j.gridline last un pass).trans
    ((Nineteen.raw_at j.r j.h j.gridline snap).trans ink.word))

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

