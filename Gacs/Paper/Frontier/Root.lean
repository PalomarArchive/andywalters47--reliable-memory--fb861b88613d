module

public import Gacs.Paper.Frontier.Machine

/-! Construct the physical Bottom consumed by target_of_epochs. Its rule is fixed by the controller and the auxiliary program text. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

/-- All choices here precede the transmitted bit, perturbation
matrix, path and query. The transition component is deliberately
absent from this list. -/
structure Chip where
  plan : Layout
  program : Source
  jobs : Uniform.Live.Access.Plan

namespace Chip
variable (p : Chip)

abbrev low : Level := ⟨p.plan,0⟩
abbrev cells := Physical.width p.low
abbrev q := bits p.low p.cells

def seed (j : Word 1) : Word (p.q+1) :=
  attach (encode (s := p.low) (k := p.cells) (idle p.low (j 0),Physical.pack (Physical.silent p.low))) false

def latent (w : Word (p.q+1)) :=
  (parse p.low p.cells (Det w)).1.val.kind = .latent

theorem initial (j : Word 1) :
    Strong.read (colorField p.low p.cells) (p.seed j) = j := by
  rw [read_color,seed,Seven.det_attach,round_trip]
  funext i
  have : i = 0 := by omega
  exact congrArg j this.symm

/-- The bottom alphabet, update, mark and both starts are
derived with the actual type of the §21 target consumer. -/
def base : Bottom where
  plan := p.plan
  q := p.q
  tr := transition p.low p.program.rules p.jobs
  marked := marked_rule p.low p.program.rules p.jobs
  color := colorField p.low p.cells
  latent := {w | p.latent w}
  init := p.seed
  sleeps j := by
    change p.latent (p.seed j)
    rw [latent,seed,Seven.det_attach,round_trip]
    rfl
  initial := p.initial

def colonyBit (w : Word (p.q+1)) : Bool :=
  decide ((parse p.low p.cells (Det w)).1.val.kind = .member)

theorem hidden (w : Word (p.q+1)) (l : w ∈ p.base.latent) : p.colonyBit w = false := by
  change (parse p.low p.cells (Det w)).1.val.kind = .latent at l
  rw [colonyBit,l]
  rfl

def floors (upper : ℕ → Layer) : Floors p.base where
  col := p.colonyBit
  asleep := p.hidden
  upper := upper

/-- On a clean §10 base input, even if its adjacency bits
are spurious, the deterministic word obeys the controller at
the two physical neighbor sites. This statement is pointwise
for every raw input and both possible fresh random bits. -/
theorem projection (i : Ten.Input (Ten.Base p.q)) (z : Ten.Base p.q)
    (m : Ten.produced (firstAlphabet p.base.latent p.base.fit) (Ten.baseTr p.base.tr) i z) :
    let a : Triple (p.q+1) := ((i.side false).1,i.center.1,(i.side true).1)
    (unpack p.low p.cells z.1).2 =
      Control.put (Control.step p.low (row p.low p.cells a))
        (ballot p.low a p.jobs) := by
  intro a
  have e : Det z.1 = p.base.tr a := congrArg Prod.fst m.2
  have b := at_bottom p.low a p.program.rules p.jobs (Rand z.1)
  change unpack p.low p.cells (attach (p.base.tr a) (Rand z.1)) = _ at b
  rw [← e,Seven.attach_back] at b
  exact congrArg Prod.snd b

end Chip

end
end Gacs.Paper.Frontier
