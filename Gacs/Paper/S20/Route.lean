module

public import Gacs.Paper.S20.AttributionTarget
public import Gacs.Paper.Lift21.Route

/-! Consumer F to E and C, hence B and A.
One interpreter, one set of rules and
one choice of frames are used for every
started path before the table or message
is revealed. This is a conditional result.
The physical layer witnesses are explicit. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (q : Scheme b)

structure Hardware where
  program : Source
  frame : ∀ n, Frame (atLevel b n) (floorAt q.levels (n+1))
  flags : ∀ n, Controls (q.read n)
  rand : ∀ n, RandSlot (q.read n)
  ink : ∀ n, Ink (q.read n)
  germ : ∀ n, Lift21.Fields (scheme q) n
  coherent : ∀ n i, (germ n i).toActor = (flags n).actor i
  uniqueVac : ∀ n, standard (q.read n)

variable (p : Hardware q) (m : Trial b c)

def Uniform :=
  ∀ n, compiled p.program (p.frame n) ∧ instruction p.program (p.frame n)

structure Physical : Prop where
  play : ∀ n w, w ∈ SelfOrg.starts m → reliable (scheme q) m n w →
    Played p.program (p.frame n) (q.read n) (hist (scheme q) n w)
      (p.flags n) (rob (scheme q) m n)
  samples : ∀ n x a, ∃ d, draws q m n x a (p.rand n) d
  present : ∀ n w, w ∈ SelfOrg.starts m → reliable (scheme q) m n w →
    reliable (scheme q) m (n+1) w → ∀ s, lasts (shown (scheme q)) w s (n+1) → descends (shown (scheme q)) w s n

/-- The history checks at the next
level are derived by decoding this
level's physical epochs and traces. -/
theorem clean (k : Uniform q p) (h : Physical q p m) : StepClean (scheme q) m := by
  intro n w j e
  refine ⟨recorded q w n,?_⟩
  exact checks p.program (p.frame n) (q.read n) (hist (scheme q) n w)
    (p.flags n) (rob (scheme q) m n) (grid q w n) e.1.1 (h.play n w j e)
    (k n).1 (k n).2 (p.uniqueVac n) rfl (rob (scheme q) m (n+1)) rfl rfl rfl rfl

/-- The actual utility bit and the descent of a lasting color pay the remaining two F outputs. -/
theorem copies_present (h : Physical q p m) :
    Copies (scheme q) m ∧ Present (scheme q) m := by
  constructor
  · intro n x a
    obtain ⟨d,k⟩ := h.samples n x a
    refine randomize q m n x a (p.rand n) ?_ d k
    intro w good z u
    exact Nineteen.transparent (q.read n) _ (grid q w n) good.2.1.1.1
      (h.play n w good.1 good.2.1).exchange
  exact h.present

/-- The physical inputs for the fixed
design consist of the played traces and
live reads (G and I), local transport (G)
and germ development (D). The physical
realization shared across all levels and
the uniform program remain to be given.
No well-behaved upper medium or memory
estimate is an assumption here. -/
theorem target_of_epochs (h : ∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Lift21.Margins d g.plan ∧ ∃ u : Scheme g,
      ∃ s : Hardware u, Uniform u s ∧
        ∀ t : Trial g d, Physical u s t ∧ LocalTransport (scheme u) t ∧
          Lift21.Development t (scheme u) s.germ) :
    SelfOrg.WideTarget := by
  apply Lift21.target_of_growth
  intro d hd
  obtain ⟨g,l,u,v,k,r⟩ := h d hd
  refine ⟨g,l,scheme u,v.germ,?_⟩
  intro t
  obtain ⟨j,a,o⟩ := r t
  obtain ⟨z,y⟩ := copies_present u v t j
  exact ⟨clean u v t k j,z,a,y,o⟩

end
end Gacs.Paper.Twenty
