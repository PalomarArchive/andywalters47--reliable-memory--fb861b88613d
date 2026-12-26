module

public import Gacs.Paper.Uniform.LiveOpcode

/-! I → F. Decode the two copy descriptors and test a
local offer using the voted scalar order. These are the
same coordinates used by the symbolic mailbox transition. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Instruction
open Twelve Twenty Template Access
open scoped Classical
noncomputable section

def bus (x : Sample) := simulated x.s (utility x.s.next)
def saved (x : Sample) := (current x).old.votes.order
def signal (x : Sample) := symbol x.s (utility x.s.next) (saved x)
def pairs (j : Bool) (x : Sample) := coords (entry (signal x) j)
def offered (i : ℕ) (x : Sample) :=
  (pairs false x).isSome && i == ((pairs false x).getD (0,0)).2

theorem offer (t : Sample) (i : Box t.s) :
    ((signal t).offer i).isSome = offered i.val t := by
  simp only [offered,pairs,coords,entry,Command.offer,Bool.false_eq_true,↓reduceIte]
  rcases (signal t).toMail with _|⟨_,j⟩
  · rfl
  by_cases h : i = j
  · simp [h]
  have k : i.val ≠ j.val := fun e => h (Fin.ext e)
  simp [h,k]

variable (m : ℕ)

def flagScale (j : Bool) : Form m 4 (fun t => 2^(flag (s := t.s) j)) := by
  cases j
  · exact Form.const 4
  exact ((Form.const 4).mul (Names.nextCopy m)).change
    (by intro t _; change 4*_ = 2^(2+Bus.copyBits t.s); rw [pow_add]; rfl)

def live : Test m 48 (fun t => saved t/2%2 = 1) :=
  (((oldOrder m).div (Form.const 2)).mod (Form.const 2)).eq (Form.const 1)

def decoded (j : Bool) : Duo m 54 (pairs j) := by
  let shift := flagScale m j
  let step := (shift.mul (Form.const 2)).change
    (g := fun t => 2^(flag (s := t.s) j+1)) (by intro t _; rw [pow_succ])
  let position := (step.mul (Names.future m).widen).change
    (g := fun t => 2^(flag (s := t.s) j+1+Bus.payloadBits t.s)) (by intro t _; exact (pow_add 2 _ _).symm)
  let word := oldOrder m
  let on := ((word.div shift.widen).mod (Form.const 2)).eq (Form.const 1)
  let i := (word.div step.widen).mod (Names.future m).widen
  let k := (word.div position.widen).mod (Names.variablePart m).widen
  let bound := Test.both (i.lt (Calendar.total m).widen) (k.lt (Calendar.count m).widen)
  let enabled := Test.both (live m).widen (Test.both on bound)
  let active := Duo.pair i k
  let q := Duo.choose enabled active.widen Duo.none
  exact (q.widen (e := 54)).rename (by
    intro t _
    exact (read (bus t) (saved t) j).symm)

theorem afterValue (j : Bool) (t : Sample) :
    (pairs j t).isSome = (entry (signal t) j).isSome := by simp [pairs,coords]

def offeredAt {k : ℕ} {i : Sample → ℕ} (x : Form m (k+54) i) :
    Flag m (k+59) (fun t => offered (i t) t) :=
  let pair := decoded m false
  Flag.both (pair.present.widen (by omega)) (x.same (pair.slot.widen (by omega)))

end
end Gacs.Paper.Uniform.Live.Instruction
