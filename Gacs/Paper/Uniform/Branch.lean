module

public import Gacs.Paper.Uniform.Process

/-! I → §9.2. The bit returned by a fragment can be a
conditional jump. Its value never selects a new local rule. -/

@[expose] public section

namespace Gacs.Paper.Uniform

open Nine

namespace Flow
variable {α β : Type} {f : Flow α} {u v : ℕ → α} {m n : ℕ} {p : Bits} {b : Bool}

def embed (f : Flow α) (send : α → β) (get : β → α) :=
  f.saved (fun x (_ : Unit) => send x) get (fun _ => ())

theorem runs.embed (r : f.runs m p u n v b) (send : α → β) (get : β → α)
    (e : ∀ x, get (send x) = x) :
    (f.embed send get).runs m p (send ∘ u) n (send ∘ v) b :=
  Path.saved r (fun x (_ : Unit) => send x) get (fun _ => ())
    (fun x _ => e x) (fun _ _ => rfl) (fun _ => ())

end Flow

namespace Process

variable {A B C : Type} [Layout A] [Layout B] [Layout C]
variable {m n k : ℕ} {p : Bits} {x : A} {y : B} {z : C} {b : Bool}
variable (f : Process A B) (g h : Process B C)

abbrev Choice := f.Mem ⊕ (g.Mem ⊕ h.Mem)

def toF : Choice f g h → f.Mem := Sum.elim id (fun _ => f.blank)
def toG : Choice f g h → g.Mem := Sum.elim (fun _ => g.blank) (Sum.elim id (fun _ => g.blank))
def toH : Choice f g h → h.Mem := Sum.elim (fun _ => h.blank) (Sum.elim (fun _ => h.blank) id)
def viaG (a : g.Mem) : Choice f g h := Sum.inr (Sum.inl a)
def viaH (a : h.Mem) : Choice f g h := Sum.inr (Sum.inr a)

def branch : Process A C where
  Mem := Choice f g h
  small := inferInstance
  blank := .inl f.blank
  send := Sum.inl ∘ f.send
  get := Sum.elim (fun _ => g.get g.blank) (Sum.elim g.get h.get)
  code := (f.code.embed Sum.inl (toF f g h)).branch
    ((Flow.changeAll (viaG f g h ∘ g.send ∘ f.get ∘ toF f g h) false).thenDo
      (g.code.embed (viaG f g h) (toG f g h)))
    ((Flow.changeAll (viaH f g h ∘ h.send ∘ f.get ∘ toF f g h) false).thenDo
      (h.code.embed (viaH f g h) (toH f g h)))

variable {f g h}

theorem Run.yes (r : f.Run m p x n y true) (l : g.Run m p y k z b) (h : Process B C) :
    (f.branch g h).Run m p x (n+1+k) z b := by
  obtain ⟨t,v,tb,u,e⟩ := r
  obtain ⟨s,w,sb,j,d⟩ := l
  have a := u.embed Sum.inl (toF f g h) (fun _ => rfl)
  have g₁ := Flow.changeAll_runs (m := m) (p := p) (u := Sum.inl ∘ v)
    (viaG f g h ∘ g.send ∘ f.get ∘ toF f g h) false
  have eq : (viaG f g h ∘ g.send ∘ f.get ∘ toF f g h) ∘ (Sum.inl ∘ v) =
      viaG f g h ∘ g.send ∘ digit y := by
    funext i; exact congrArg (viaG f g h ∘ g.send) (e i)
  rw [eq] at g₁
  have g₂ := j.embed (viaG f g h) (toG f g h) (fun _ => rfl)
  exact ⟨t+(1+s),_,by omega,a.yes (g₁.thenDo g₂) _,d⟩

theorem Run.no (r : f.Run m p x n y false) (l : h.Run m p y k z b) (g : Process B C) :
    (f.branch g h).Run m p x (n+1+k) z b := by
  obtain ⟨t,v,tb,u,e⟩ := r
  obtain ⟨s,w,sb,j,d⟩ := l
  have a := u.embed Sum.inl (toF f g h) (fun _ => rfl)
  have h₁ := Flow.changeAll_runs (m := m) (p := p) (u := Sum.inl ∘ v)
    (viaH f g h ∘ h.send ∘ f.get ∘ toF f g h) false
  have eq : (viaH f g h ∘ h.send ∘ f.get ∘ toF f g h) ∘ (Sum.inl ∘ v) =
      viaH f g h ∘ h.send ∘ digit y := by
    funext i; exact congrArg (viaH f g h ∘ h.send) (e i)
  rw [eq] at h₁
  have h₂ := j.embed (viaH f g h) (toH f g h) (fun _ => rfl)
  exact ⟨t+(1+s),_,by omega,a.no (h₁.thenDo h₂) _,d⟩

/-- Local rewiring after f, preserving the branch indication.
This is part of the output port with no additional pass. -/
def port (f : Process A B) (v : Col B → Col C) : Process A C :=
  ⟨f.Mem,f.small,f.blank,f.send,v ∘ f.get,f.code⟩

theorem Run.port (r : f.Run m p x n y b) (v : Col B → Col C)
    (e : ∀ i, v (digit y i) = digit z i) : (f.port v).Run m p x n z b := by
  obtain ⟨t,w,tb,u,d⟩ := r
  exact ⟨t,w,tb,u,fun i => (congrArg v (d i)).trans (e i)⟩

def fromPort (f : Process B C) (v : Col A → Col B) : Process A C :=
  ⟨f.Mem,f.small,f.blank,f.send ∘ v,f.get,f.code⟩

theorem Run.fromPort (r : g.Run m p y n z b) (v : Col A → Col B)
    (e : ∀ i, v (digit x i) = digit y i) : (g.fromPort v).Run m p x n z b := by
  obtain ⟨t,w,tb,u,d⟩ := r
  have eq : g.send ∘ digit y = (g.send ∘ v) ∘ digit x := by
    funext i; exact congrArg g.send (e i).symm
  rw [eq] at u
  exact ⟨t,w,tb,u,d⟩

end Process
end Gacs.Paper.Uniform
