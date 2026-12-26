module

public import Gacs.Paper.Uniform.Frame

/-! I → §9.2. Typed multi-pass fragments for the fixed interpreter.
The types below describe registers spanning the tape, not the local
alphabet. A physical column carries only one bit of each integer.
Every transfer to a fresh register costs one full round trip. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine

class Layout (A : Type) where
  Cell : Type
  small : Finite Cell
  blank : Cell
  read : A → ℕ → Cell

attribute [instance] Layout.small
abbrev Col (A : Type) [Layout A] := Layout.Cell A
abbrev digit {A : Type} [Layout A] := @Layout.read A _

instance : Layout ℕ := ⟨Bool,inferInstance,false,Nat.testBit⟩
instance : Layout Bool := ⟨Bool,inferInstance,false,fun b _ => b⟩
instance : Layout Unit := ⟨Unit,inferInstance,(),fun _ _ => ()⟩
instance {A B : Type} [Layout A] [Layout B] : Layout (A × B) :=
  ⟨Col A × Col B,inferInstance,(@Layout.blank A _,@Layout.blank B _),
    fun x i => (digit x.1 i,digit x.2 i)⟩

structure Process (A B : Type) [Layout A] [Layout B] where
  Mem : Type
  small : Finite Mem
  blank : Mem
  send : Col A → Mem
  get : Mem → Col B
  code : Flow Mem

namespace Process
attribute [instance] small

variable {A B C D : Type} [Layout A] [Layout B] [Layout C] [Layout D]
variable {m n k : ℕ} {p : Bits} {x : A} {y : B} {z : C} {b c : Bool}
variable {f : Process A B} {g : Process B C}

def Run (f : Process A B) (m : ℕ) (p : Bits) (x : A) (n : ℕ) (y : B) (b : Bool) :=
  ∃ t v, t ≤ n ∧ f.code.runs m p (f.send ∘ digit x) t v b ∧
    ∀ i, f.get (v i) = digit y i

theorem Run.bound (h : f.Run m p x n y b) (e : n ≤ k) : f.Run m p x k y b := by
  obtain ⟨t,v,l,r,d⟩ := h
  exact ⟨t,v,l.trans e,r,d⟩

/-- Purely local wiring is charged a pass in each direction. -/
def wire (v : Col A → Col B) (flag : Bool := false) : Process A B :=
  ⟨Col A,inferInstance,@Layout.blank A _,id,v,Flow.changeAll id flag⟩

theorem wires (v : Col A → Col B) (b : Bool) (e : ∀ i, v (digit x i) = digit y i) :
    (wire v b).Run m p x 1 y b :=
  ⟨1,_,le_rfl,Flow.changeAll_runs _ _,e⟩

def keep (A : Type) [Layout A] (flag : Bool := false) : Process A A := wire id flag

theorem keeps (x : A) (b : Bool := false) : (keep A b).Run m p x 1 x b :=
  wires _ b (fun _ => rfl)

/-- A fragment may run on the first operand while the second
stays exactly where it was. -/
def retain (f : Process A B) (C : Type) [Layout C] : Process (A × C) (B × C) :=
  ⟨f.Mem × Col C,inferInstance,(f.blank,@Layout.blank C _),
   fun x => (f.send x.1,x.2),fun y => (f.get y.1,y.2),
   f.code.saved Prod.mk Prod.fst Prod.snd⟩

theorem Run.retain (h : f.Run m p x n y b) (z : C) :
    (f.retain C).Run m p (x,z) n (y,z) b := by
  obtain ⟨t,v,l,r,d⟩ := h
  exact ⟨t,_,l,r.left (digit z),fun i => Prod.ext (d i) rfl⟩

def seq (f : Process A B) (g : Process B C) : Process A C :=
  ⟨f.Mem × g.Mem,inferInstance,(f.blank,g.blank),
   fun x => (f.send x,g.blank),fun y => g.get y.2,
   ((f.code.saved Prod.mk Prod.fst Prod.snd).thenDo
     (Flow.changeAll (fun y => (y.1,g.send (f.get y.1))) false)).thenDo
     (g.code.saved (fun x y => (y,x)) Prod.snd Prod.fst)⟩

theorem Run.seq (h : f.Run m p x n y b) (l : g.Run m p y k z c) :
    (f.seq g).Run m p x (n+1+k) z c := by
  obtain ⟨t,v,tb,r,d⟩ := h
  obtain ⟨s,w,sb,h,e⟩ := l
  have a := (r.left (fun _ => g.blank)).thenDo
    (Flow.changeAll_runs (fun y => (y.1,g.send (f.get y.1))) false)
  have u : (fun y : f.Mem × g.Mem => (y.1,g.send (f.get y.1))) ∘
      (fun i => (v i,g.blank)) = fun i => (v i,(g.send ∘ digit y) i) := by
    funext i
    exact Prod.ext rfl (congrArg g.send (d i))
  rw [u] at a
  exact ⟨t+1+s,_,by omega,a.thenDo (h.right v),e⟩

/-- Each repeated fragment overwrites its own scratch at the
input boundary. Neither the control graph nor the alphabet grows
when the number of iterations grows. -/
def loop (f : Process A A) : Process A A :=
  { f with code := (f.code.branch (Flow.changeAll (f.send ∘ f.get) true)
    (Flow.changeAll id false)).repeatWhile }

variable {f₀ : Process A A} {u v : A}

theorem Run.last (h : f₀.Run m p x n u false) :
    f₀.loop.Run m p x (n+1) u false := by
  obtain ⟨t,w,k,r,d⟩ := h
  have l := r.no (Flow.changeAll_runs id false) (Flow.changeAll (f₀.send ∘ f₀.get) true)
  exact ⟨t+1,_,by omega,l.last,d⟩

theorem Run.more (h : f₀.Run m p x n u true) (l : f₀.loop.Run m p u k v false) :
    f₀.loop.Run m p x (n+1+k) v false := by
  obtain ⟨t,w,tb,r,d⟩ := h
  obtain ⟨s,z,sb,l',e⟩ := l
  have a := r.yes (Flow.changeAll_runs (f₀.send ∘ f₀.get) true) (Flow.changeAll id false)
  have u' : (f₀.send ∘ f₀.get) ∘ w = f₀.send ∘ digit u := funext fun i => congrArg f₀.send (d i)
  rw [u'] at a
  exact ⟨t+1+s,_,by omega,a.more l',e⟩

end Process
end Gacs.Paper.Uniform
