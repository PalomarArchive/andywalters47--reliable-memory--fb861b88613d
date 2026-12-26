module

public import Gacs.Paper.Frontier.ReceiptLink

/-! §18.1. A date-sensitive predicate on a tagged bit propagates from the actual selected predecessor. Receipt-lane stamps cannot be issued locally. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
abbrev History := ℕ → ℕ → Bool → Prop

def authentic (s : Level) (f : History) (z : Live.Stamp) (b : Bool) :=
  z.origin = z.target ∧ z.target < s.Q ∧ z.posted < s.U ∧ f z.target z.posted b

def carries (s : Level) (f : History) (d l : Bool) (m : Memory) :=
  ∀ ⦃z⦄, m.rack (!d) l .util = some z → authentic s f z (m.narrow (register d l))

def coming (s : Level) (f : History) (d l : Bool) (v : Ten.Input View) :=
  ∀ ⦃m⦄, pathFrom s v d l m → carries s f d m (v.side d).old

def producedHere (f : History) (l : Bool) (v : Ten.Input View) :=
  l = false → f v.center.head.addr.toNat v.center.head.age
    (v.center.old.narrow (Slot.box Slot.util false))

theorem size {s : Level} {f : History} {letter : Live.Letter} {b : Bool}
    (a : ∀ ⦃z⦄, letter = some z → authentic s f z b) : (Store.header s).optional.ok letter := by
  cases letter with
  | none => intro x e; contradiction
  | some z =>
    obtain ⟨eq,t,u,_⟩ := a rfl
    have bound : z.target < s.U := by unfold Level.U; omega
    exact Store.valid_stamp _ _ (by rw [eq];exact bound) bound u

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

