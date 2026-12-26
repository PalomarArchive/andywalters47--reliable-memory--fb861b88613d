module

public import Gacs.Paper.Physical.Step
public import Gacs.Paper.Frontier.Word
public import Gacs.Paper.Control.Occupied

/-! Bind the bottom word transition to Control.step, with its actual §18–19 decision and work tracks. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

def unpack (s : Level) (k : ℕ) (a : Word (bits s k+1)) : S s :=
  (Rand a,(parse s k (Det a)).1.val)

def row (s : Level) (k : ℕ) (r : Triple (bits s k+1)) : Ten.Input (S s) :=
  ⟨unpack s k r.2.1,fun j => unpack s k (if j then r.2.2 else r.1),
    fun j => decide (Control.fits True (unpack s k r.2.1) (unpack s k (if j then r.2.2 else r.1)))⟩

variable (s : Level) (k : ℕ) (r : Triple (bits s k+1))

/-- Uniform bottom spacing makes erasure impossible even on
a raw perturbed triple. This uses the actual occupied-step lemma. -/
theorem filled : (Control.step s (row s k r)).kind ≠ .vac :=
  Control.full _ (parse s k (Det r.2.1)).1.property
    (fun j => (parse s k (Det (if j then r.2.2 else r.1))).1.property)
    (fun h _ => decide_eq_true (.inl ⟨trivial,.inl h⟩))

/-- Every occupied output of the controller flips the time
mark. No additional clock rule is attached to the automaton. -/
theorem ticks (i : Ten.Input (S s)) (a : (Control.step s i).kind ≠ .vac) :
    (Control.step s i).tick = !i.center.2.tick := by
  rw [Control.step,Control.update,Control.commit_kind] at a
  rw [Control.step,Control.update,Control.commit,ite_eq_right a]
  rfl

/-- The outside serialization reserves color and time mark.
The program never treats these two bits as the kind. -/
def siteLetter (s : Level) (a : Word (bits s (Physical.width s)+1)) : Physical.Letter s :=
  (unpack s (Physical.width s) a,
   Physical.readPage s (parse s (Physical.width s) (Det a)).2)

variable (i : Triple (bits s (Physical.width s)+1))
  (P : Nine.Rules) (p : Uniform.Live.Access.Plan)

def neighborhood : Physical.Input s :=
  ⟨siteLetter s i.2.1,fun j => siteLetter s (if j then i.2.2 else i.1),
    fun j => decide (Control.fits True (siteLetter s i.2.1).1 (siteLetter s (if j then i.2.2 else i.1)).1)⟩

theorem same_input :
    Physical.raw (neighborhood s i) = row s (Physical.width s) i := rfl

def ballot := (Physical.switch p (neighborhood s i)).effect.vote

/-- The only writes outside Control.step are its physical
decision and work page. Both use the same old decoded triple. -/
def parallel : Pad s (Physical.width s) :=
  (⟨Control.put (Control.step s (row s (Physical.width s) i)) (ballot s i p),by
    rw [Control.put_kind]
    exact filled s _ i⟩,
   Physical.pack (Physical.write P p (neighborhood s i)))

def transition (s : Level) (P : Nine.Rules) (p : Uniform.Live.Access.Plan) :
    MarkedRule (bits s (Physical.width s)) := fun z => encode (parallel s z P p)

/-- The old local-rule interface receives exactly the head
written by the physical switch, after either new random bit. -/
theorem at_bottom (j : Bool) :
    unpack s (Physical.width s) (attach (transition s P p i) j) =
    (j,Control.put (Control.step s (row s (Physical.width s) i)) (ballot s i p)) := by
  rw [unpack,Seven.rand_attach,Seven.det_attach,transition,round_trip]
  rfl

/-- All auxiliary fields are written too, including all
separate wide lanes and the literal instruction tape. -/
theorem executed (j : Bool) :
    siteLetter s (attach (transition s P p i) j) =
    ((j,(Physical.switch p (neighborhood s i)).control),
      Physical.write P p (neighborhood s i)) := by
  rw [siteLetter,at_bottom,Physical.control,same_input,Seven.det_attach,transition,round_trip]
  exact Prod.ext rfl (Physical.round_trip _)

/-- The marked-rule obligation holds for every old input,
including opaque words that are not in the embedding's range. -/
theorem marked_rule : Seven.timeMark (transition s P p) := by
  intro v e
  have z := congrArg (fun a => (parse s (Physical.width s) a).1.val.tick) e
  dsimp only [transition] at z
  rw [round_trip] at z
  change (Control.put (Control.step s (row s _ v)) _).tick = (row s _ v).center.2.tick at z
  rw [Control.put_tick,ticks s _ (filled s _ v)] at z
  exact (Bool.not_eq_self _).mp z

end
end Gacs.Paper.Frontier
