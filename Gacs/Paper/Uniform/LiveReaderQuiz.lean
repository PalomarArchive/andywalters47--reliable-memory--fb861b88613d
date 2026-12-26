module

public import Gacs.Paper.Uniform.LiveReaderCompare

/-! §19.5. Literal dispatch for the entire validation, vacancy and Rand test. Every absent instruction has an explicit empty row. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Recover.Test (Small Tile)
open Parity.Syntax (branch)
variable {V : Sample → Option Tile} {Q : Sample → Level}

def logic (z : Form m 148 Z) (k : ℕ) (f : Small) :
    Wiring m 196 (fun t => Recover.Test.logic k f (Z t) (I t)) :=
  let last := Wiring.choose ((z.eq (Form.const 1)).widen (e:=194))
    (line Recover.Test.ceiling (Operation.fixed (f.act k)))
    (line k (Operation.fixed (.copy (none,Recover.Test.ceiling))))
  branch ((z.eq (Form.const 0)).widen (e:=194))
    (line Recover.Test.save (Operation.fixed (.fill f.control))) last

def invoke (h : Form m 40 H) (z : Form m 148 Z) (i : Form m 64 I)
    (entry : Entry m V) :
    Wiring m 196 (fun t =>
      ((V t).map (Recover.Test.issue (H t))).getD (fun _ _ => {}) (Z t) (I t)) := by
  cases entry with
  | empty => exact Wiring.clear
  | fixed k f => exact logic (I:=I) z k f
  | compare k a n b => exact compareField h a n b k z i

def quiz (q : Desk.Scale m Q) (h : Form m 40 H) (z : Form m 147 Z) (i : Form m 64 I) :
    Wiring m 197 (fun t => Recover.Test.stage (Q t) (H t) (Z t) (I t)) := by
  let tests := Chart.review q h
  let a := z.div (timeTile h).widen
  let f := z.mod (timeTile h).widen
  let table := fun (k : ℕ) (t : Sample) =>
    ((Recover.Test.quiz (Q t) (H t))[k]?.map (Recover.Test.issue (H t))).getD
      (fun _ _ => {}) (Z t % Recover.Test.duration (H t)) (I t)
  exact bounded a.widen table (fun k => invoke h f i (tests.lookup k)) tests.size (by
    intro t k e
    have v : (Recover.Test.quiz (Q t) (H t)).length ≤ k := (tests.length t).trans_le e
    simp only [table,List.getElem?_eq_none v,Option.map_none,Option.getD_none])

end
end Gacs.Paper.Uniform.Live.Recover.Script

