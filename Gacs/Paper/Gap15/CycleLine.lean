module

public import Gacs.Paper.Gap15.CycleDate
public import Gacs.Paper.Uniform.BootReady

/-! §19.7 → §17.2. A simultaneous, fully encoded work row. The next state is the literal §9 rule including both scalar and packet instructions. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Turn.Powered

open Twelve Thirteen Frontier Gacs.Paper.Uniform Uniform.Template
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level} {a : Upper.Sizes} {t : ℕ} {b : Bool} {x : ℤ}

abbrev Line (s : Level) (a : Upper.Sizes) := ℤ → Upper.Raw s a
def view (z : Line s a) (x : ℤ) : Sample :=
  ⟨s,a,⟨z x,fun j => z (x+sign j),fun _ => true⟩⟩

def controls (z : Line s a) := fun x => Upper.peel (z x)

def start (b : Bool) (u : ℤ → Word (Upper.aux s a)) (c : ℤ → Bool) : Line s a :=
  fun x => (c x,(tiled s.next b x).2,u x)

def run (v : Writer) (z : Line s a) (c : ℕ → ℤ → Bool) : ℕ → Line s a
  | 0 => z
  | t+1 => fun x => (c t x,Table.output v (view (run v z c t) x))

/-- A row of members with the repeating clock. At Process
the actual stored decision must allow this member to live. -/
structure Sound (b : Bool) (z : Line s a) (t : ℕ) : Prop where
  clock : rowAt b (controls z) t
  latch : ∀ x, clockAt s.next (seat s.next x) t = s.next.process →
    (z x).2.1.result.doomed = false

theorem initial (b : Bool) (u : ℤ → Word (Upper.aux s a)) (c : ℤ → Bool) :
    Sound b (start (s:=s) (a:=a) b u c) 0 :=
  ⟨fun x => tiled_start s.next b x,fun _ _ => rfl⟩

namespace Sound
variable {z : Line s a} (o : Sound b z t)
include o

theorem clean (x : ℤ) : Table.clean (view z x) := by
  have k (y : ℤ) : (z y).2.1.kind ≠ .vac := by
    have h : (z y).2.1.kind = .member := (o.clock y).here
    simp [h]
  exact ⟨fun g => k x g.1,fun _ g => k _ g.1⟩

/-- The actual old row suffices for the controlled output,
independently of the program writing the next decision. -/
theorem next_member (x : ℤ) :
    Cycling b (seat s.next x) (t+1) (Template.next (view z x)) := by
  apply Cycling.advance o.clock x
  intro h
  apply o.latch x
  exact (o.clock x).age.symm.trans h.1

theorem next_row (v : Writer) (c : ℤ → Bool) :
    rowAt b (controls (s:=s) (a:=a) (fun x => (c x,Table.output v (view z x)))) (t+1) := by
  intro x
  have e := Binary.injective (view z x).s
    ((Table.executed v _ (o.clean x)).1.trans (v.control calls (view z x)))
  change Cycling b (seat s.next x) (t+1) (Table.output v (view z x)).1
  rw [e]
  exact (o.next_member x).install _

end Sound

end
end Gacs.Paper.Seventeen.Turn.Powered
