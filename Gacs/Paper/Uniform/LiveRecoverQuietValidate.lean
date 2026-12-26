module

public import Gacs.Paper.Uniform.LiveRecoverQuiet
public import Gacs.Paper.Uniform.LiveRecoverEndGuard

/-! §19.1. The header tests and final rewrite preserve every reserved bit other than the single requested destination. Inputs and the two other argument lanes require no extra reset. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Test
open Gacs.Strong (Word)
open Twelve Parity
variable {H s i j t a n u m b k r l : ℕ} {x : Parity.Trace}
set_option synthInstance.maxSize 1024

open Recover.Tree
variable {q : Level} {d : Point.Addr} {g : Gate} {z : ℕ}

theorem compareQuiet (e : Reserved j) (h : 112 ≤ k) : Still j (check H s n b k) := by
  intro y i
  unfold check gathered stagesOf pulse cycle Parity.normalize
  unfold Reserved at e
  split_ifs <;> first | apply sweep_keeps (Reserved.outside e) | (apply other; try simp only [save,ceiling,inverseSlot])
  all_goals omega

theorem logicQuiet (e : Reserved j) (h : 112 ≤ k) (f : Small) : Still j (logic k f) := by
  unfold Reserved at e
  intro y i
  unfold logic
  split_ifs <;> apply other <;> (try simp only [save,ceiling]) <;> omega

theorem certifyQuiet (e : Reserved j) : Still j (stage q H) := by
  apply Still.play
  intro op h
  have lo := (measuredGuard h).1
  cases op with
  | test => exact compareQuiet e lo
  | op _ f => exact logicQuiet e lo f

theorem endQuiet (e : Reserved j) (small : d.val < 60) (diff : j ≠ d.val)
    (a b : Line) : Still j (Point.sweep d k a b) := by
  intro y i
  let c := Point.patch d (decide (i<k)) (a i) (b i)
  change (Point.issue c y).action j = _
  rw [Point.issue]
  cases h : c[y]? with
  | none => rfl
  | some op =>
    have lo := (Point.permitted small (List.mem_of_getElem? h)).1
    unfold Reserved at e
    exact other _ (by omega)

theorem finalQuiet (e : Reserved j) (small : d.val < 60) (diff : j ≠ d.val)
    (a b : Line) : Still j (finalize q H d a b) :=
  (certifyQuiet e).join (endQuiet e small diff a b)

end Gacs.Paper.Uniform.Live.Recover.Test

