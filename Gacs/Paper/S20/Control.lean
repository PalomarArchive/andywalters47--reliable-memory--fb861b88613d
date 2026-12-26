module

public import Gacs.Paper.S20.Retrieve
public import Gacs.Paper.S09.Interpret
public import Gacs.Paper.Wide.Gate

/-! Consumer F, Eval and Proc-payload,
Algorithms 19.5–12. The symbolic commands
are interpreted after the scalar part.
For 3.1 Update-payload and Refresh-payload
preserve the same abstract packet because
Pl-trans is the allowed identity. Raw
packet copies and clearing are explicit. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)

structure Source where
  machine : Nine.Computer
  interpr : Nine.Bits
  rules : Nine.Rules
  cost : ℕ

variable {s : Level} {A : Layer} (p : Source)

/-- One slot has the width of a *complete* upper payload field
packet. Unrestricted wide auxiliaries occupy separate slots.
The last portion of the complement is reserved for scalar data. -/
def mailCount (s : Level) := s.plan.h - 1
abbrev Box (s : Level) := Fin (mailCount s)
abbrev Piece (s : Level) := Fin s.next.P
abbrev Window (s : Level) := Fin (s.next.P + mailCount s)
abbrev Packets (s : Level) (w : ℕ) := Window s → Word w

def payloadAt (i : Piece s) : Window s := Fin.castAdd (mailCount s) i
def mailAt (j : Box s) : Window s := Fin.natAdd s.next.P j

/-- §19.8 lists both local copies. The two descriptors and the
§18 peer-mail moves are distinct. The pointwise Work instructions
of §§19.2 and 19.7 have lower priority than these moves. No command
contains packet data. All sources are old inputs or the first local copy. -/
structure Command (s : Level) (n w : ℕ) where
  reset : Bool
  header : Word n
  toMail : Option (Piece s × Box s)
  fromMail : Option (Piece s × Box s)
  peer : Box s → Option (Bool × Box s)
  localOp : Box s → LaneOp s

namespace Command
variable {n w : ℕ} (k : Command s n w) (u : Ten.Input (Packets s w))

/-- The first local copy takes priority over movement of an
old message on the same destination. -/
def offer (j : Box s) : Option (Piece s) :=
  match k.toMail with
  | some (i,z) => if j = z then some i else none
  | none => none

/-- 19.11 reads its local sources in program order. A
concurrent 18.1 move must not feed a post-switch value to a
local read in the same old triple. -/
def posted (j : Box s) : Word w :=
  match k.offer j with
  | some i => u.center (payloadAt i)
  | none => u.center (mailAt j)

def receive (i : Piece s) : Word w :=
  match k.fromMail with
  | some (z,j) => if i = z then k.posted u j else u.center (payloadAt i)
  | none => u.center (payloadAt i)

/-- Each vote reads already masked old ports, at one bit offset. -/
def source (u : Ten.Input (Packets s w)) (a : LaneSource s) : Word w :=
  match a.1 with
  | none => u.center (mailAt a.2)
  | some b => u.side b (mailAt a.2)

def sent (j : Box s) : Word w :=
  match k.offer j with
  | some i => u.center (payloadAt i)
  | none =>
    match k.peer j with
    | some (d,z) => u.side d (mailAt z)
    | none => (k.localOp j).run (u.center (mailAt j)) (source u)
end Command

/-- Refresh and the memory theorem's identity Pl-trans preserve
decoded data. The local packet copies follow 19.11. Execution
here specifies their decoded result, not physical delivery. -/
def execute {n w : ℕ} (k : Command s n w) (u : Ten.Input (Packets s w)) :
    Word n × Packets s w :=
  (k.header,if k.reset then fun _ _ => false else Fin.append (k.receive u) (k.sent u))

/-- Take bulk data from the same three §10 ports as the
simulated rule. Arbitrary unobserved neighbors are suppressed. -/
def bulk {X Y : Type} {n w : ℕ} (L : Ten.Alphabet X Y)
    (project : Y → Word n × Packets s w) (i : Ten.Input X) :
    Ten.Input (Packets s w) :=
  let v := Fourteen.ports L i
  ⟨(project (L.det v.center)).2,fun j => (project (L.det (v.side j))).2,v.adjacent⟩

theorem ports_twice {X Y : Type} (L : Ten.Alphabet X Y) (i : Ten.Input X) :
    Fourteen.ports L (Fourteen.ports L i) = Fourteen.ports L i := by
  unfold Fourteen.ports
  congr 1
  · funext j
    by_cases b : Fourteen.seenLetter L (i.side j) <;> simp only [b,↓reduceIte]
    split <;> rfl
  · funext j
    by_cases b : Fourteen.seenLetter L (i.side j)
    · by_cases c : L.present i.center <;> simp [b,c]
    simp only [b,↓reduceIte,and_false]
    split <;> rfl

theorem bulk_ports {X Y : Type} {n w : ℕ} (L : Ten.Alphabet X Y)
    (project : Y → Word n × Packets s w) (i : Ten.Input X) :
    bulk L project (Fourteen.ports L i) = bulk L project i := by
  simp only [bulk,ports_twice]

structure Frame (s : Level) (A : Layer) where
  n : ℕ
  w : ℕ
  params : Nine.Params
  load : A.S → (Bool → Bool) → Word n
  /-- What the program is shown of an input. -/
  view : Ten.Input A.S → Ten.Input A.S
  project : A.D → Word n × Packets s w
  separate : Function.Injective project
  command : Word n → Command s n w
  space : ℕ
  pos : ℕ
  time : ℕ
  width : space+1 ≤ s.Q
  budget : 3*time ≤ s.compute

variable (f : Frame s A)

def argument (k : Ten.Input A.S) : Triple f.n :=
  let i := f.view k
  (f.load (i.side false) (fun _ => false),f.load i.center i.adjacent,
    f.load (i.side true) (fun _ => false))

def outgoing (k : Ten.Input A.S) (d : Word f.n) :=
  execute (f.command d) (bulk A.L f.project (f.view k))

def instruction :=
  ∀ k, Ten.clean A.L k → f.project (A.Tr k) =
    outgoing f k (Nine.runRules p.rules f.params (argument f k))

def compiled :=
  Nine.computes p.machine p.interpr p.rules f.params f.n p.cost f.space f.pos ∧
  Nine.workTime p.cost (Nine.text p.rules f.params).length f.n ≤ f.time

structure Strip (k : Ten.Input A.S) (z : A.S) where
  old : Config ℤ (Nine.Tape (Nine.computer p.machine).work)
  result : Word f.n
  read : ∀ i : Fin f.n, evolve (Nine.computer p.machine).Tr
    (Nine.reset _ f.space (Nine.inputText p.interpr p.rules f.params (argument f k)) old)
    f.time (f.pos+i.val:ℤ) 1 = Nine.binaryLetter (result i)
  action : f.project (A.L.det z) = outgoing f k result

/-- The actual bit interval at the
chosen date gives exactly the assembled
simulated result. All old work contents
outside the reset strip are permitted. -/
theorem executed (g : compiled p f) (u : instruction p f) {k : Ten.Input A.S}
    {z : A.S} (d : Ten.clean A.L k) (c : Strip p f k z) :
    A.L.det z = A.Tr k := by
  have l := (Nine.computes_commutative ..).mpr g.1
  have a : c.result = Nine.runRules p.rules f.params (argument f k) := by
    funext i
    have b := (c.read i).symm.trans
      (Nine.interpret_strip l (argument f k) f.time g.2 c.old i)
    cases v : c.result i <;> cases w : Nine.runRules p.rules f.params (argument f k) i <;>
      simp [v,w,Nine.binaryLetter] at b ⊢
  exact f.separate (by rw [c.action,a,u k d])

end
end Gacs.Paper.Twenty
