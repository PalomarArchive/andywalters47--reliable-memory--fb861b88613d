module

public import Gacs.Paper.Uniform.Fabric

/-! I → F. The symbolic commands commute with slicing every
source and destination into the actual lower width. At a
selected offset no operation can inspect any other offset.
There is no hidden read from either neighbor's payload. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Twenty Frontier
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level} {n : ℕ}

def lane (i : Fin (span s)) (v : Packets s (width s.next)) : Packets s (width s) :=
  fun t => read s (v t) i

def sources (i : Fin (span s)) (u : Ten.Input (Packets s (width s.next))) :
    Ten.Input (Packets s (width s)) :=
  ⟨lane i u.center,fun j => lane i (u.side j),u.adjacent⟩

def replicate (k : Command s n (width s.next)) : Command s n (width s) :=
  ⟨k.reset,k.header,k.toMail,k.fromMail,k.peer,k.localOp⟩

variable (k : Command s n (width s.next)) (u : Ten.Input (Packets s (width s.next)))
  (i : Fin (span s))

private theorem post (j : Box s) : read s (k.posted u j) i =
    (replicate k).posted (sources i u) j := by
  simp only [Command.posted,Command.offer,replicate]
  split <;> rfl

private theorem receive (j : Piece s) : read s (k.receive u j) i =
    (replicate k).receive (sources i u) j := by
  simp only [Command.receive,replicate]
  split
  · split
    · exact post k u i _
    rfl
  rfl

private theorem send (j : Box s) : read s (k.sent u j) i =
    (replicate k).sent (sources i u) j := by
  simp only [Command.sent,Command.offer,replicate]
  split
  · rfl
  split
  · rfl
  have reads : (Command.source (sources i u)) =
      fun a => read s (Command.source u a) i := by
    funext a
    rcases a with ⟨_|b,z⟩ <;> rfl
  rw [reads]
  exact (k.localOp j).slice (fun v => address s (i,v))
    (u.center (mailAt j)) (Command.source u)

/-- A physical piece of an active copy needs only the matching
piece of the indicated old field. Reset is also pointwise. -/
theorem across :
    lane i (Twenty.execute k u).2 =
      (Twenty.execute (replicate k) (sources i u)).2 := by
  by_cases e : k.reset = true
  · simp only [Twenty.execute,e,replicate,↓reduceIte]; rfl
  have f : ¬(replicate k).reset = true := e
  simp only [Twenty.execute,ite_eq_right e,ite_eq_right f]
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [lane,Fin.append_left,Fin.append_left]
    exact receive k u i a
  rw [lane,Fin.append_right,Fin.append_right]
  exact send k u i b

/-- Obtain the wide bank by collecting the distributed answers.
A column of the logical bank selects a field, it does not allocate
an extra physical window for every field. -/
def collect (a : Fin (span s) → Packets s (width s)) : Packets s (width s.next) :=
  fun t => gather s (fun j => a j t)

theorem decoded :
    collect (fun j => (Twenty.execute (replicate k) (sources j u)).2) =
      (Twenty.execute k u).2 := by
  funext t
  rw [collect]
  simp only [← across,lane]
  exact assemble s _

/-- 19.11 sends a packet into mail before reading mail back.
On a shared address the second copy takes the new value, even
when a simultaneous §18 transfer addresses that mailbox. -/
theorem ordered (a b : Piece s) (j : Box s)
    (occupied : k.reset = false) (out : k.toMail = some (a,j)) (get : k.fromMail = some (b,j)) :
    (Twenty.execute k u).2 (payloadAt b) = u.center (payloadAt a) ∧
    (Twenty.execute k u).2 (mailAt j) = u.center (payloadAt a) := by
  simp [Twenty.execute,occupied,payloadAt,mailAt,Fin.append_right,Fin.append_left,
    Command.receive,Command.sent,Command.posted,Command.offer,get,out]

/-- The same masked ports as Upper.send feed the actual slices.
This result specifies the necessary data action after a broadcast.
It carries no delivery or fault-recovery hypothesis. -/
theorem outgoing (a : ℕ) (P : Nine.Rules) (F : Nine.Params)
    (x : Ten.Input (Upper.Raw s (layout s a))) :
    let z := layout s a
    let c := (z.bus s).command (Upper.command s z P F x)
    let r := Twenty.bulk (Upper.alphabet s.next (Upper.aux s z)) (Upper.project s z) x
    collect (fun j => (Twenty.execute (replicate c) (sources j r)).2) =
      (Upper.send s z P F x).2 :=
  decoded _ _

end
end Gacs.Paper.Uniform.Fabric
