module

public import Gacs.Paper.Uniform.LiveReaderOp

/-! §9.9. A fixed list of instructions is part of the literal. Selecting a row costs an ordinary comparison per entry. Only stack height is bounded independently of the list length. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Parity.Syntax (branch)

def directory (a : Form m 166 A) (items : ℕ → Sample → Orders)
    (row : ∀ k, Wiring m 196 (items k)) : (n : ℕ) →
    Wiring m 197 (fun t => if A t < n then items (A t) t else {})
  | 0 => (Wiring.clear (m:=m) (d:=196)).rename (by intro _;simp)
  | n+1 =>
    (branch ((a.eq (Form.const n)).widen (e:=195)) (row n)
      (directory a items row n)).rename (by
        intro t
        by_cases h : A t = n
        · simp [h]
        have lt : A t < n+1 ↔ A t < n := by omega
        simp [h,lt])

def bounded (a : Form m 166 A) (items : ℕ → Sample → Orders)
    (row : ∀ k, Wiring m 196 (items k)) (n : ℕ) (empty : ∀ t k, n ≤ k → items k t = {}) :
    Wiring m 197 (fun t => items (A t) t) :=
  (directory a items row n).rename (by intro t;split; rfl; exact (empty _ _ (by omega)).symm)

open Recover.Tree

def fields (w : Form m 40 W) (i : Form m 63 I) (z : Form m 150 Z)
    (code : List Recover.Tree.Op) :
    Wiring m 197 (fun t => Recover.Tree.columns (W t) code (Z t) (I t)) := by
  let len := Parity.Syntax.length w
  let v := z.mod len.widen
  let g := i.div w.widen
  let ix := i.mod w.widen
  let data := fun (k : ℕ) (t : Sample) => ((code[k]?.map (Recover.Tree.Op.run (W t) (I t/W t))).getD
    (fun _ _ => {})) (Z t%Parity.charge (W t)) (I t%W t)
  apply bounded (A:=fun t => Z t/Parity.charge (W t)) (z.div len.widen).widen data _ code.length
  · intro _ _ e
    simp only [data,List.getElem?_eq_none e,Option.map_none,Option.getD_none]
  intro k
  unfold data
  cases code[k]? with
  | none => exact Wiring.clear
  | some a => exact pulse w g.widen ix.widen v a

end
end Gacs.Paper.Uniform.Live.Recover.Script

