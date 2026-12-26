module

public import Gacs.Paper.Uniform.LiveRecoverPriority

/-! §19.1. The complete solver for t = 4. Starts at the raw received symbols in 97, and returns the installed decoder’s output in 96, including the least passing trial and the all-failed fallback. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

namespace Tape

def solver := join (measure 8) (.join (compete (List.range 5)) (.localOp proposed (.leaf contender)))

theorem solved {x : Trace} (p : Executes d n x t solver) :
    slot d n x (atEnd d n t solver) proposed = Wire.correct 4 (slot d n x t received) := by
  obtain ⟨m,l⟩ := p.both
  obtain ⟨r,c⟩ := l.both
  have h := compete_eq r (initial m) (fun k e => by have := List.mem_range.mp e;omega)
  rw [solver,afterJoin,afterJoin]
  funext i
  exact (c.applied (by decide) i).trans (congrFun h.2 i)

theorem decoded {x : Trace} (p : Executes d (n+2*4) x t solver)
    (i : Fin n) :
    slot d (n+2*4) x (atEnd d (n+2*4) t solver) proposed (i.castAdd (2*4)) =
      Wire.decode (n:=n) (t:=4) (slot d (n+2*4) x t received) i :=
  congrFun (solved p) _

theorem sumsUsed : solver.sweeps = 48 := by rfl

theorem costMeasure (h : k ≤ 8) : (measure k).instructions ≤ 23*k := by
  induction k with
  | zero => exact le_rfl
  | succ j ih =>
    have a := ih (by omega)
    have b := (factorBill received (by omega : j < 8)).1
    rw [measure,instructions,observeAt,instructions,instructions,instructions]
    omega

theorem costChallenge (h : k ≤ 8) : (challenge k).instructions ≤ 2+32*k := by
  induction k with
  | zero => exact le_rfl
  | succ j ih =>
    have a := ih (by omega)
    have b := (factorBill proposed (by omega : j < 8)).1
    have c := inspectBill.1
    simp only [challenge,observeAt,instructions]
    omega

theorem costAttempt (h : k ≤ 4) : (attempt k).instructions ≤ 16267 := by
  have a := (guessBill h).1
  have b := costChallenge (le_rfl : 8 ≤ 8)
  have c := pickBill.1
  rw [attempt,instructions,instructions,instructions,instructions]
  omega

theorem costCompete {rs : List ℕ} (h : ∀ k ∈ rs, k ≤ 4) :
    (compete rs).instructions ≤ 2+rs.length*16267 := by
  induction rs with
  | nil => exact le_rfl
  | cons k rs ih =>
    have a := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have b := costAttempt (h _ List.mem_cons_self)
    rw [compete,instructions,List.length_cons]
    omega

theorem chargedWork : solver.instructions ≤ 81523 := by
  have a := costMeasure (le_rfl : 8 ≤ 8)
  have b := costCompete (rs:=List.range 5) (fun j m => by have := List.mem_range.mp m;omega)
  rw [List.length_range] at b
  have c : (localOp proposed (.leaf contender)).instructions = 2 := by rfl
  rw [solver,instructions,instructions,c]
  omega

end Tape

end Gacs.Paper.Uniform.Live.Recover.Tree

