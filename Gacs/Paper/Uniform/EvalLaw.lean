module

public import Gacs.Paper.Uniform.EvalTape
public import Gacs.Paper.Uniform.Progress

/-! I and J → F, Algorithms 19.5 and 19.7. On the actual
occupied output of the uniform transition, Initialize writes
the required initial tape and Interpret takes exactly a
guarded Marching Soldiers step. An observation after an idle
operation is also allowed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier Table
open scoped Classical
noncomputable section

variable (M : Computer) {α : Type} [Fintype α] [Nonempty α]
  (f : Feeder) (a : Tracks α) (s : Spare) (x : Sample)

def projection {t : Level} {u : Upper.Sizes} (d : Upper.Output t u) : Track M α :=
  Table.low (Track M α) (Nat.ofBits ((u.bus t).utilityOfAux d.2))

def after := projection M (α := α) (Table.output (rule M f a s) x)

structure Proper (M : Computer) (α : Type) [Fintype α] (x : Sample) : Prop where
  clean : Table.clean x
  present : (next x).kind ≠ .vac
  origin : x.data.center.2.1.kind ≠ .vac
  room : Table.size (Track M α) ≤ Boot.available x

theorem update (h : Proper M α x) :
    after M f a s x = (refreshed M α f x.blur,a.store x.blur) :=
  installed x (program M f a) s h.clean h.present h.origin h.room

def symbolAt (X : Text) (n : ℕ) (p : ℤ) :=
  if 0 < p ∧ p < n then some (X[(p-1).toNat]?.getD .star) else none

theorem start (h : Proper M α x) (e : reset x.blur) {X : Text} {n : ℕ} {p : ℤ}
    (v : f.symbol x.blur = symbolAt X n p) :
    (after M f a s x).1 = setup (bigger M.work) X n p := by
  rw [update M f a s x h,refreshed,ite_eq_left e,v]
  unfold symbolAt setup
  split <;> rfl

theorem advance (h : Proper M α x) (e : running x.blur) :
    (after M f a s x).1 = step M α x.blur := by
  rw [update M f a s x h,refreshed,ite_eq_right (no_reset x.blur e),ite_eq_left e]

theorem rest_step (h : Proper M α x) (e : ¬reset x.blur) (p : ¬running x.blur) :
    (after M f a s x).1 = cpt M α .center x.blur := by
  rw [update M f a s x h,refreshed,ite_eq_right e,ite_eq_right p]

/-- A physical writing event is aligned to an observed row
before and after the event. Only the active case needs the
two presented neighboring tapes. This states sampling and
alignment conditions, not equality with the simulated step. -/
def change (η : Gacs.Paper.Rows ℤ (Full M.work)) (t : ℕ) (p : ℤ) :=
  ∃ y : Sample, Proper M α y ∧ ¬reset y.blur ∧
    η (t+1) p = (after M f a s y).1 ∧
    cpt M α .center y.blur = η t p ∧
    (running y.blur → cpt M α .left y.blur = η t (p-1) ∧ cpt M α .right y.blur = η t (p+1))

variable {η : Gacs.Paper.Rows ℤ (Full M.work)} {t : ℕ} {p : ℤ}

theorem ticks (e : η (t+1) p = η t p ∨ change M f a s η t p) :
    η (t+1) p = η t p ∨ η (t+1) p = nextRow (marching M) (η t) p := by
  rcases e with e|⟨y,h,g,b,u,q⟩
  · exact .inl e
  by_cases v : running y.blur
  · right
    rw [b,advance M f a s y h v,step,(q v).1,u,(q v).2]
    rfl
  exact .inl (b.trans ((rest_step M f a s y h g v).trans u))

end
end Gacs.Paper.Uniform.Template.Eval
