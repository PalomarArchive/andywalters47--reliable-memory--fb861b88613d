module

public import Gacs.Paper.Uniform.LiveParityCheck

/-! §19.1. One bidirectional scan, either a copy selected by
distance or a running XOR. Every tick uses a single old-source
write. Two buffers per series keep a repeated switch idempotent.
A boundary never consults an exterior operand. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


def carrier := 92
def transit := 93
def shadow := 94
def result := 95

inductive Mode where
  | ignore
  | take
  | add
  deriving DecidableEq, Inhabited

def Mode.use (old data : Bool) : Mode → Bool
  | .ignore => old
  | .take => data
  | .add => data ^^ old

def tap : Mode → Act
  | .ignore => .copy (none,result)
  | .take => .copy (none,carrier)
  | .add => .xor (none,carrier) (none,result)

def pull (N : ℕ) (dir : Bool) (i : ℕ) :=
  if (if dir then i+1 < N else 0 < i) then Act.copy (some dir,carrier)
  else .fill false

abbrev Choice := ℕ → ℕ → Mode

def sweep (N src : ℕ) (dir : Bool) (a : Choice) : Job := fun z i =>
  let r := (z-1)%4
  if z = 0 then write carrier (.copy (none,src))
  else if r = 0 then write transit (pull N dir i)
  else if r = 1 then write shadow (tap (a ((z-1)/4) i))
  else if r = 2 then write result (.copy (none,shadow))
  else write carrier (.copy (none,transit))

def span (N : ℕ) := 1+4*N
def beat (t r : ℕ) := t+span r

theorem beat_zero (t : ℕ) : beat t 0 = t+1 := rfl
theorem beat_next (t r : ℕ) : beat t (r+1) = beat t r+4 := by unfold beat span; omega

variable {x : Trace} {N src : ℕ} {dir : Bool} {a : Choice}

def Sweeps (N src : ℕ) (dir : Bool) (a : Choice) (x : Trace) (t : ℕ) :=
  Plays N x t (span N) (sweep N src dir a)

variable (p : Sweeps N src dir a x t)
include p

theorem first (h : i < N) : x (beat t 0) i carrier = x t i src := by
  have q := p 0 (by unfold span; omega) i h carrier (by decide)
  rw [sweep,ite_eq_left rfl,written] at q
  exact q

theorem spare (h : i < N) (b : k < Slot.boxes) (e : k < carrier ∨ result < k) :
    x (t+span N) i k = x t i k := by
  apply Plays.unchanged p b h
  intro z _
  unfold carrier result at e
  unfold sweep
  dsimp only
  split_ifs <;> apply other <;> simp only [carrier,transit,shadow,result] <;> omega

theorem segment (h : i < N) (u : r < N) (j : ℕ) (l : j < 4) (k : ℕ)
    (b : k < Slot.boxes) :
    x (beat t r+j+1) i k =
      actBit (source (x (beat t r+j)) i) (x (beat t r+j) i k)
        ((if j = 0 then write transit (pull N dir i)
         else if j = 1 then write shadow (tap (a r i))
         else if j = 2 then write result (.copy (none,shadow))
         else write carrier (.copy (none,transit))).action k) := by
  have q := p (span r+j) (by unfold span; omega) i h k b
  rw [sweep] at q
  rw [ite_eq_right (by unfold span; omega),show (span r+j-1)%4=j by unfold span;omega,
    show (span r+j-1)/4=r by unfold span;omega,← Nat.add_assoc] at q
  exact q


end
end Gacs.Paper.Uniform.Live.Parity

