module

public import Gacs.Paper.Frontier.Binary

/-! §19.5. A parser using the actual field widths. Success is equivalent to the given binary representation, including the upper endpoint exclusions on non-power-of-two ranges. No enumeration of the control state. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Parse
open Gacs.Strong (Word)
open Eleven Twelve Thirteen Fourteen
open Frontier.Binary
set_option synthInstance.maxSize 1024

variable {A B : Type} {a : Format A} {b : Format B}

structure Parser (a : Format A) where
  get : Word a.width → Option A
  exactRead : ∀ w x, get w = some x ↔ a.put x = w

def product (p : Parser a) (q : Parser b) : Parser (pair a b) where
  get w := (p.get (fun i => w (Fin.castAdd b.width i))).bind fun x =>
    (q.get (fun i => w (Fin.natAdd a.width i))).map (x,·)
  exactRead w x := by
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff,p.exactRead,q.exactRead]
    constructor
    · rintro ⟨l,e,r,k,rfl⟩
      change Fin.append (a.put l) (b.put r) = _
      rw [e,k]
      exact Fin.append_castAdd_natAdd
    rintro rfl
    exact ⟨x.1,funext (fun i => (Fin.append_left _ _ i).symm),
      x.2,funext (fun i => (Fin.append_right _ _ i).symm),rfl⟩

def conv {f : B → A} {u : Function.Injective f} (p : Parser a) (g : A → Option B)
    (h : ∀ x y, g x = some y ↔ f y = x) : Parser (via a f u) where
  get w := (p.get w).bind g
  exactRead w y := by
    simp only [Option.bind_eq_some_iff,h]
    exact ⟨fun ⟨x,e,k⟩ => (congrArg a.put k).trans ((p.exactRead w x).mp e),
      fun e => ⟨f y,(p.exactRead w _).mpr e,rfl⟩⟩

def iso {f : B → A} {u : Function.Injective f} (p : Parser a) (g : A → B)
    (l : ∀ x, f (g x) = x) : Parser (via a f u) :=
  conv p (some ∘ g) (by
    intro x y
    rw [Function.comp_apply,Option.some.injEq]
    exact ⟨fun h => (congrArg f h.symm).trans (l x),fun h => u ((l x).trans h.symm)⟩)

def oneBit : Parser bit where
  get w := some (w (0:Fin 1))
  exactRead w x := by
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      funext i
      exact congrArg w (Subsingleton.elim (0:Fin 1) i)
    rintro rfl
    rfl

def directions (p : Parser a) : Parser (both a) := by
  unfold both
  exact iso (product p p) (fun v j => if j then v.2 else v.1) (by intro x; rfl)

def bounded (n : ℕ) : Parser (number n) where
  get w := if h : Nat.ofBits w < n then some ⟨Nat.ofBits w,h⟩ else none
  exactRead w x := by
    constructor
    · split
      · intro e
        obtain rfl := Option.some.inj e
        funext i
        exact (Nat.testBit_ofBits w).trans (dite_eq_left i.isLt)
      intro e
      contradiction
    rintro rfl
    rw [unpack,dite_eq_left x.isLt]

end Gacs.Paper.Uniform.Live.Recover.Parse

