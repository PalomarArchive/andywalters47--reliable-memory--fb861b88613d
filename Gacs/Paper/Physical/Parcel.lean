module

public import Gacs.Paper.Physical.Page

/-! §18.1 and §19.8 → physical bottom. Use the same two packet copies, mailbox movement, and one-bit gates as the simulated command. The physical packet count requires no predecessor. -/

@[expose] public section

namespace Gacs.Paper.Physical
open Eleven Twelve Frontier Gacs.Paper.Uniform Uniform.Live
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level}

namespace Mail
open Twenty
variable {n w : ℕ}

abbrev ArrayAt (s : Level) (n w : ℕ) :=
  Fin (n + mailCount s) → Word w

def pick (s : Level) (n : ℕ) (z : Option (ℕ × ℕ)) :
    Option (Fin n × Box s) := do
  let (i,m) ← z
  return (← Orders.small i,← Orders.small m)

variable (o : Orders) (u : Ten.Input (ArrayAt s n w))

def offer (n : ℕ) (j : Box s) : Option (Fin n) :=
  match pick s n o.put with
  | some (i,z) => if j = z then some i else none
  | none => none

def posted (j : Box s) : Word w :=
  match offer o n j with
  | some i => u.center (Fin.castAdd (mailCount s) i)
  | none => u.center (Fin.natAdd n j)

def receive (i : Fin n) : Word w :=
  match pick s n o.get with
  | some (z,j) => if i = z then posted o u j else u.center (Fin.castAdd (mailCount s) i)
  | none => u.center (Fin.castAdd (mailCount s) i)

def source (a : LaneSource s) : Word w :=
  match a.1 with
  | none => u.center (Fin.natAdd n a.2)
  | some b => u.side b (Fin.natAdd n a.2)

def sent (j : Box s) : Word w :=
  match offer o n j with
  | some i => u.center (Fin.castAdd (mailCount s) i)
  | none =>
    match Orders.shift s (o.move j.val) with
    | some (d,z) => u.side d (Fin.natAdd n z)
    | none => ((Orders.gate s (o.action j.val)).getD .identity).run
        (u.center (Fin.natAdd n j)) (source u)

def deliver : ArrayAt s n w := Fin.append (receive o u) (sent o u)

/-- Specializing to the packet count of the next medium gives
exactly the packet projection of Twenty.execute on the active
order. This includes malformed indices and simultaneous writes. -/
theorem same (v : Ten.Input (Packets s w)) :
    deliver (s:=s) (n:=s.next.P) o v =
    (execute (n:=1) (s:=s)
      ⟨false,fun _ => false,Orders.pick s o.put,Orders.pick s o.get,
       fun j => Orders.shift s (o.move j.val),
       fun j => (Orders.gate s (o.action j.val)).getD .identity⟩ v).2 := by
  simp only [deliver,execute,Bool.false_eq_true,ite_false]
  congr 1
  · funext k
    simp only [receive,Command.receive,posted,Command.posted,offer,Command.offer,mailAt,payloadAt,
      show pick s s.next.P = Orders.pick s from rfl]
    rcases Orders.pick s o.get with _|⟨i,j⟩
    · rfl
    rcases Orders.pick s o.put with _|⟨u,m⟩
    · rfl
    by_cases e : j = m <;> simp [e]
  funext j
  simp only [sent,Command.sent,offer,Command.offer,mailAt,payloadAt,
    show pick s s.next.P = Orders.pick s from rfl]
  rcases Orders.pick s o.put with _|⟨i,m⟩
  · rfl
  by_cases e : j = m <;> simp [e]
  rfl

end Mail

end
end Gacs.Paper.Physical
