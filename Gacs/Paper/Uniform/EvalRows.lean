module

public import Gacs.Paper.Uniform.EvalLaw

/-! J → I, 8.11 in Algorithm 19.5. Reduce all three strip
obligations to the observed local writes and a physical
schedule of services. The evidence does not postulate the
answer, that a switch is enabled, or the simulated step.
It still needs actual lower histories with these ports,
setup letters, elapsed dates and occupancy. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (M : Computer) {α : Type} [Fintype α] [Nonempty α]
  (f : Feeder) (a : Tracks α) (s : Table.Spare)
  (X : Bits) (n : ℕ) (η : Gacs.Paper.Rows ℤ (Full M.work)) (T v : ℕ)

def prepared (x : Sample) (p : ℤ) :=
  Proper M α x ∧ reset x.blur ∧ f.symbol x.blur = symbolAt (Nine.letters X) n p ∧
    η 0 p = (after M f a s x).1

def aligned (x : Sample) (t : ℕ) (p : ℤ) :=
  Proper M α x ∧ ¬reset x.blur ∧ η (t+1) p = (after M f a s x).1 ∧
    cpt M α .center x.blur = η t p ∧
    (running x.blur → cpt M α .left x.blur = η t (p-1) ∧ cpt M α .right x.blur = η t (p+1))

/-- A sampled local history. None designates an unchanged
site. Some x designates a specific write on the old input x.
Each active window contains an actual served write at each
interior site. -/
structure Screen where
  boot : ℤ → Sample
  events : ℕ → ℤ → Option Sample
  dates : ℕ → ℕ
  load : ∀ p, closed n p → prepared M f a s X n η (boot p) p
  hold : ∀ t p, closed n p → events t p = none → η (t+1) p = η t p
  read : ∀ t p x, closed n p → events t p = some x → aligned M f a s η x t p
  limit : dates T ≤ v
  progress : ∀ i, i < T → dates i ≤ dates (i+1)
  paid : ∀ i, i < T → ∀ p, inner n p → ∃ t x, dates i ≤ t ∧ t < dates (i+1) ∧
    events t p = some x ∧ running x.blur

namespace Screen
variable {M f a s X n η T v} (z : Screen M f a s X n η T v)
include z

theorem run : Run M X n η := by
  constructor
  · intro p h
    obtain ⟨g,b,w,q⟩ := z.load p h
    exact q.trans (start M f a s (z.boot p) g b w)
  intro t p h
  apply ticks M f a s
  cases e : z.events t p with
  | none => exact .inl (z.hold t p h e)
  | some x => exact .inr ⟨x,z.read t p x h e⟩

theorem windows : Uniform.windows M n η T v := by
  refine ⟨z.dates,z.limit,fun i u => ⟨z.progress i u,?_⟩⟩
  intro p h _
  obtain ⟨t,x,l,r,e,g⟩ := z.paid i u p h
  refine ⟨t,l,r,?_⟩
  obtain ⟨k,_,b,d,y⟩ := z.read t p x (Uniform.inside h) e
  rw [b,advance M f a s x k g,step,(y g).1,d,(y g).2]
  rfl

end Screen

end
end Gacs.Paper.Uniform.Template.Eval
