module

public import Gacs.Paper.Uniform.LiveCleanLine

/-! §§19.7–12. On the complete synchronous tiling, the two
decoded rows are the given input and one actual upper switch with
the same program. The upper draw comes from the lower physical
letter at the root on the scheduled call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Clean
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


def draws (p : Plan) (l : ℕ → Lower s) (i : ℤ) :=
  (l (Draw.first p s.next) (anchor s i)).1

theorem trueDraw (v : Literal p m) (d : Seed s) (i : ℤ) :
    draws p (d.line v) i = d.coins (Draw.first p s.next) (anchor s i) := by
  unfold draws
  generalize Draw.first p s.next = k
  cases k <;> rfl

def image (u : Higher s) := fun i => some (u i)

def stepped (v : Literal p m) (u : Higher s) (l : ℕ → Lower s) : Higher s :=
  Turn.Powered.run (machine v) u (fun _ => draws p l) 1

theorem upper (v : Literal p m) (u : Higher s) (l : ℕ → Lower s) (i : ℤ) :
    stepped v u l i =
      oneStep v (draws p l i) (triple (expand u) (anchor s i)) := by
  rw [arguments]
  rfl

/-- Only a single upper call uses the sampled row of coins. -/
def Switch (v : Literal p m) (room : Slot.boxes ≤ mailCount s) (u : Higher s) (d : Seed s) :=
  readLine room (d.line v 0) = image u ∧
  readLine room (d.line v (Rest.common s.next)) = image (stepped v u (d.line v))

theorem reads (u : Higher s) {paint : Bool} (ok : live paint u)
    (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (coins : ℕ → ℤ → Bool) (spare : Extra s)
    (room : Slot.boxes ≤ mailCount s) :
    Switch v room u (start u paint coins spare) := by
  constructor
  · funext i
    have g := matchReading room
      (atZero (expand u) paint coins spare room (anchor_root s i) fund)
    rw [expand_anchor] at g
    exact g
  funext i
  change decode _ _ _ = some (stepped _ _ _ _)
  rw [upper,trueDraw]
  exact matchReading room (atFinish (expand u) (allowed ok) (anchor_root s i)
    codec mode fund coins spare room)


end
end Gacs.Paper.Uniform.Live.Systematic.Clean
