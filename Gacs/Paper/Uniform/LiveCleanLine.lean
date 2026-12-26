module

public import Gacs.Paper.Uniform.LiveCleanDecode

/-! §§19.3, 19.5. A complete upper physical line. The
colony at Q⋅i carries its letter at i. The two real neighboring
roots give the ordinary arguments i−1 and i+1, with true
adjacency. No separately chosen upper view. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Clean
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


abbrev Higher (s : Level) := Turn.Powered.Line s.next (slots Access.fixed s.next)

def anchor (s : Level) (i : ℤ) := (s.next.Q : ℤ) * i

def expand (u : Higher s) : UpperRow s := fun k => u (k / s.next.Q)

theorem anchor_root (s : Level) (i : ℤ) : Turn.seat s.next (anchor s i) = 0 := by
  simp [Turn.seat,anchor]

theorem expand_anchor (u : Higher s) (i : ℤ) : expand u (anchor s i) = u i := by
  have h : 0 < s.next.Q := (Eleven.lengths s.next.plan s.next.n).2.2.2.1
  have k : (s.next.Q : ℤ) ≠ 0 := by omega
  rw [expand,anchor,Int.mul_ediv_cancel_left _ k]

theorem neighbor (s : Level) (i : ℤ) (b : Bool) :
    peer s.next (anchor s i) b = anchor s (i + sign b) := by
  rw [anchor,anchor,peer,mul_add]
  rfl

/-- All letters are live and have the color c. -/
def live (c : Bool) (u : Higher s) := ∀ i, (u i).2.1.kind.live ∧ (u i).2.1.core.val.color = c

theorem allowed {c : Bool} {u : Higher s} (ok : live c u) : honest (expand u) c :=
  fun _ _ => ok _

theorem arguments (u : Higher s) (i : ℤ) :
    triple (expand u) (anchor s i) = (Turn.Powered.view u i).data := by
  unfold triple
  have neighbors : (fun b => expand u (peer s.next (anchor s i) b)) =
      fun b => u (i + sign b) := by
    funext b
    rw [neighbor,expand_anchor]
  rw [neighbors,expand_anchor]
  rfl

def start (u : Higher s) (paint : Bool) (coins : ℕ → ℤ → Bool) (spare : Extra s) :=
  seed (expand u) paint coins (placedData (expand u) spare)

def readLine (room : Slot.boxes ≤ mailCount s) (l : Lower s) :=
  fun i => decode room l (anchor s i)


end
end Gacs.Paper.Uniform.Live.Systematic.Clean
