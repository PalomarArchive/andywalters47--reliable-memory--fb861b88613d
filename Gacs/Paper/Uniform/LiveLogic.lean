module

public import Gacs.Paper.Uniform.LiveLabels

/-! I → F. The actual old scalar selector determines up
to three drawer locations and an operation on three fixed
staging slots. Invalid used operands give the identity.
Invalid unused operands have no effect. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Instruction
open Twelve Twenty
noncomputable section

def reference (s : Level) (n : ℕ) : Option Operand :=
  (Bus.sourceOf s n).map operand

theorem readRef (s : Level) (n : ℕ) :
    reference s n = if n/4 < mailCount s ∧ n%4 < 3 then
      some (if n%4 = 0 then Slot.arg 1 else if n%4 = 1 then Slot.arg 0 else Slot.arg 2,
        n/4*span s) else none := by
  unfold reference Bus.sourceOf
  by_cases h : n/4 < mailCount s
  · rw [dite_eq_left h]
    have ht : n%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases n%4 <;> simp [h,operand,home]
  rw [dite_eq_right h]
  simp [h]

def noneAt (b : Bool) : Circuit := ⟨fun _ => none, .fill b⟩
def allAt (a b c : Operand) : Circuit :=
  ⟨fun k => some (if k == 0 then a else if k == 1 then b else c),
    .vote (none,loadSlot 0) (none,loadSlot 1) (none,loadSlot 2)⟩

def fallback (s : Level) (i : ℕ) := (Slot.arg 1,i*span s)

def logic (s : Level) (i tag : ℕ) (a b c : Option Operand) : Circuit :=
  if tag = 1 then noneAt false
  else if tag = 2 then noneAt true
  else if tag = 3 ∧ a.isSome then single (a.getD (0,0))
  else if (tag = 4 ∨ tag = 5) ∧ a.isSome ∧ b.isSome then
    double (a.getD (0,0)) (b.getD (0,0)) (tag == 4)
  else if tag = 6 ∧ a.isSome ∧ b.isSome ∧ c.isSome then
    allAt (a.getD (0,0)) (b.getD (0,0)) (c.getD (0,0))
  else single (fallback s i)

def micro (s : Level) (i n : ℕ) : Circuit :=
  let w := 2^Bus.moveBits s
  logic s i (n%8) (reference s (n/8%w)) (reference s (n/8/w%w))
    (reference s (n/8/w/w%w))

theorem resolve {s : Level} (j : Box s) (n : ℕ) :
    fromGate j (Bus.opOf s n) = micro s j.val n := by
  simp only [Bus.opOf,micro,reference]
  generalize Bus.sourceOf s (n/8%2^Bus.moveBits s) = a
  generalize Bus.sourceOf s (n/8/2^Bus.moveBits s%2^Bus.moveBits s) = b
  generalize Bus.sourceOf s (n/8/2^Bus.moveBits s/2^Bus.moveBits s%2^Bus.moveBits s) = c
  have bound : n%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases n%8 <;> cases a <;> cases b <;> cases c <;> try rfl
  simp only [fromGate,Option.map_some]
  congr 1
  funext k
  cases k == 0 <;> cases k == 1 <;> rfl

def selected (s : Level) (n i : ℕ) (post : Bool) : Circuit :=
  let a := remote s n i
  if post then single (postSlot,0)
  else if a.isSome then single (a.getD (0,0)) else micro s i (gateNumber s n i)

private theorem removePeer {s : Level} (p : Option (Bool × Box s)) (c : Circuit) :
    (match p with
     | some (b,m) => single (operand (s := s) (some b,m))
     | none => c) =
      (if (p.map (fun v => operand (s := s) (some v.1,v.2))).isSome then
        single ((p.map (fun v => operand (s := s) (some v.1,v.2))).getD (0,0))
       else c) := by
  rcases p with _|⟨i,j⟩ <;> rfl

private theorem stage {s : Level} (b : Bus s) (n : ℕ) (j : Box s) :
    circuit (b.command (word b n)) j =
      selected s n j.val (((b.command (word b n)).offer j).isSome) := by
  rw [circuit,selected,localGate,resolve]
  rw [← peerSlot b n j]
  split
  · rfl
  exact removePeer (s := s) ((b.command (word b n)).peer j) _

theorem chosen (t : Template.Sample) (j : Box t.s) :
    circuit (signal t) j = selected t.s (saved t) j.val (offered j.val t) := by
  rw [← offer t j]
  unfold signal symbol
  exact stage (simulated t.s (Access.utility t.s.next)) _ j

end
end Gacs.Paper.Uniform.Live.Instruction
