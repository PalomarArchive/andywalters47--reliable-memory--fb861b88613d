module

public import Gacs.Paper.Uniform.EvalAge

/-! I → F, Algorithm 19.5, Initialize and Interpret. Compile
the actual guarded transition and the initializer into the
same specification language as Control.step. Both the state
alphabet and machine are fixed before choosing any level.
The tape input and the adjacent work tracks require literal
expressions of their own. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Nine Twelve Frontier Table
open scoped Classical
noncomputable section

scoped instance : Fintype Letter := Fintype.ofEquiv (Strong.Word 2) Gacs.Paper.standard
scoped instance : Nonempty Letter := ⟨.star⟩

def branch {α : Type} [Fintype α] {d : ℕ} {p : Sample → Prop} {f g : Sample → α}
    (e : Gate d p) (a : Wire d f) (b : Wire d g) [DecidablePred p] :
    Wire (d+2) (fun x => if p x then f x else g x) :=
  (choose e a b).rename (by intro x; by_cases h : p x <;> simp only [h,↓reduceIte])

variable (M : Computer) (α : Type) [Fintype α] [Nonempty α]
abbrev Track := Full M.work × α

def oldTrack (k : Direction) (x : Sample) : Track M α := atPort (Track M α) k x
def cpt (k : Direction) (x : Sample) := (oldTrack M α k x).1
def rest (k : Direction) (x : Sample) := (oldTrack M α k x).2
def original (k : Direction) : Wire 29 (fun y => oldTrack M α k y.blur) := old (Track M α) k

def tape (k : Direction) : Wire 35 (fun y => cpt M α k y.blur) :=
  lookup (original M α k) (fun z => idx z.1)

def strip (k : Direction) : Wire 35 (fun y => rest M α k y.blur) :=
  lookup (original M α k) (fun z => idx z.2)

/-- The endpoint has no input symbol. An interior star is
the actual star of the input tape. -/
def init : Option Letter → Full M.work
  | none => wall _
  | some a => initialized _ a

def step (x : Sample) := marching M (cpt M α .left x,cpt M α .center x,cpt M α .right x)
def iterate : Wire 45 (fun y => step M α y.blur) :=
  Table.triple (tape M α .left) (tape M α .center) (tape M α .right)
    (fun l c r => idx (marching M (l,c,r)))

/-- The reader for the prepared input must itself be a
literal expression. No post-state is passed to it. -/
structure Feeder where
  symbol : Sample → Option Letter
  read : Wire 200 (fun x => symbol x.blur)

variable (f : Feeder)
def refreshed (x : Sample) : Full M.work :=
  if reset x then init M (f.symbol x)
  else if running x then step M α x else cpt M α .center x

def localUpdate : Wire 210 (fun y => refreshed M α f y.blur) :=
  branch (p := fun y => reset y.blur) atReset.widen
    (lookup f.read (fun a => idx (init M a))).widen
    (branch (p := fun y => running y.blur) march.widen
      (iterate M α).widen (tape M α .center).widen)

set_option genInjectivity false in
structure Tracks (β : Type) [Fintype β] where
  store : Sample → β
  issue : Sample → Control.Decision
  write : Wire 245 (fun x => store x.blur)
  vote : Block 180 (fun _ => Binary.result) (fun x => issue x.blur)

variable {α} (a : Tracks α)
def program : Table.Program (Track M α) where
  field x := (refreshed M α f x,a.store x)
  latches := a.issue
  code := Table.pair (localUpdate M α f).widen a.write (fun c t => idx (c,t))
  latchCode := a.vote

def rule (s : Spare) := writer (program M f a) s

end
end Gacs.Paper.Uniform.Template.Eval
