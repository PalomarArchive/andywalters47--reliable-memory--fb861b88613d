module

public import Gacs.Paper.Frontier.Word
public import Gacs.Paper.Control.Output
public import Gacs.Paper.Control.Tone
public import Gacs.Paper.Frontier.Binary
public import Gacs.Paper.Uniform.Wire

/-! The same finite rule on each simulated alphabet. Only the program parameters and tape width vary across levels. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

namespace Upper
abbrev Data (s : Level) (k : ℕ) := D s × Word k
abbrev Letter (s : Level) (k : ℕ) := Bool × Data s k

def peel (z : Letter s k) : S s := (z.1,z.2.1)
def select (i : Ten.Input (Letter s k)) : Ten.Input (S s) :=
  ⟨peel i.center, fun j => peel (i.side j),i.adjacent⟩
def vacancy (s : Level) (k : ℕ) : Letter s k := (false,Control.blankData s,fun _ => false)

/-- The same letter in the color c. -/
def dye (c : Bool) (z : Letter s k) : Letter s k := (z.1,Control.tint c z.2.1,z.2.2)

/-- A vacancy has no color of its own. It is clean in both. -/
def alphabet (s : Level) (k : ℕ) : Ten.Alphabet (Letter s k) (Data s k) where
  fits a b := Control.fits (s.n = 0) (peel a) (peel b)
  vacancy := ⟨{v | v.2.1.kind = .vac},vacancy s k,rfl⟩
  bad := {v | v.2.1.kind = .vac ∧ dye false v ≠ vacancy s k}
  holes := fun _ h => h.1
  latent := {v | v.2.1.kind = .latent}
  sleeping _ h q := Kind.noConfusion (h.symm.trans q)
  fields := Equiv.refl _

/-- The auxiliary tape does not change which neighbors feed
the controller. In particular, both alphabets suppress latent
neighbors and the same adjacency bits. -/
theorem ports (i : Ten.Input (Letter s k)) :
    select (Fourteen.ports (alphabet s k) i) =
    Fourteen.ports (Control.alphabet s) (select i) := by
  unfold Fourteen.ports
  change Ten.Input.mk (peel i.center)
    (fun j => peel (if Fourteen.seenLetter (alphabet s k) (i.side j) then i.side j else
      (alphabet s k).vacancy.vac)) _ = _
  congr 1
  · funext j
    exact apply_ite peel _ _ _

/-- Each auxiliary tape has scalar utility
and complete wide fields, including packets and mailboxes.
The scalar interpreter sees only their symbolic indices. -/
structure Sizes where
  utility : ℕ
  packet : ℕ

def Sizes.bus (a : Sizes) (s : Level) : Uniform.Bus s :=
  ⟨Binary.width s.next,a.utility,a.packet⟩

variable (s : Level) (a : Sizes)
abbrev aux := (a.bus s).aux
abbrev total := (a.bus s).count
abbrev Raw := Letter s.next (aux s a)
abbrev Output := Data s.next (aux s a)

def load (z : Raw s a) (adj : Bool → Bool) : Word (total s a) :=
  (a.bus s).load (Binary.code z.2.1) z.2.2 z.1 adj

def project (z : Output s a) : Word (total s a) × Packets s a.packet :=
  (a.bus s).project (Binary.code z.1) z.2

/-- No hidden projection can identify two different control
or payload outputs. The assertion includes noncanonical inputs. -/
theorem separate : Function.Injective (project s a) := by
  intro x y e
  have k := (a.bus s).project_inj (d := Binary.code x.1) (e := Binary.code y.1)
    (a := x.2) (c := y.2) e
  exact Prod.ext (Binary.injective s.next k.1) k.2

def triple (i : Ten.Input (Raw s a)) : Triple (total s a) :=
  (load s a (i.side false) (fun _ => false), load s a i.center i.adjacent,
    load s a (i.side true) (fun _ => false))

def readBit {n : ℕ} (w : Word n) (k : ℕ) := if h : k < n then w ⟨k,h⟩ else false

/-- The final four raw control bits are Decision, in Binary.result
order. The interpreter computes those bits, and only those bits
drive the decision latch. -/
def latch (s : Level) (w : Word (Binary.width s)) : Control.Decision :=
  let n := Binary.width s
  ⟨readBit w (n-4),fun j => readBit w (n-(if j then 2 else 3)),readBit w (n-1)⟩

variable (P : Nine.Rules) (F : Nine.Params)
def command (i : Ten.Input (Raw s a)) :=
  Nine.runRules P F (triple s a i)

def send (i : Ten.Input (Raw s a)) :=
  execute ((a.bus s).command (command s a P F i))
    (bulk (alphabet s.next (aux s a)) (project s a) i)

def write (i : Ten.Input (Raw s a)) : Output s a :=
  let d := Control.update (select i)
  let z := send s a P F i
  (Control.put d (latch s.next ((a.bus s).controlOf z.1)),
    if d.kind = .vac then fun _ => false else (a.bus s).join ((a.bus s).utilityOf z.1) z.2)

def tr (i : Ten.Input (Raw s a)) : Output s a :=
  write s a P F (Fourteen.ports (alphabet s.next (aux s a)) i)

variable (i : Ten.Input (Raw s a))

/-- The upper head follows the shared control law on every
input, whether or not the external uniform simulation has
already been justified. -/
theorem head :
    (tr s a P F i).1 = Control.put (Control.step s.next (select i))
      (latch s.next ((a.bus s).controlOf
        (send s a P F (Fourteen.ports (alphabet s.next (aux s a)) i)).1)) := by
  simp only [tr,write,ports,Control.step_eq]

theorem kind : (tr s a P F i).1.kind = (Control.step s.next (select i)).kind :=
  (congrArg Control.D.kind (head s a P F i)).trans (Control.put_kind _ _)

end Upper

end
end Gacs.Paper.Frontier
