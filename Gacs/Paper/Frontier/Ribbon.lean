module

public import Gacs.Paper.Uniform.LiveParityPlan
public import Gacs.Paper.Uniform.LiveParityHeaderWord
public import Gacs.Paper.Uniform.LiveParityExtract
public import Gacs.Paper.Frontier.LetterRead

/-! §19.5 → §20. Read the complement as columns in its systematic
header. At each address the last lane is the narrow bit and all
preceding lanes are the wide drawer. A Rand write updates exactly
one cell and one lane of that array. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Strong (Word)
open scoped Classical
noncomputable section
namespace Ribbon
open Parity.Height

variable {s : Level} {r : ℕ}

abbrev HeaderBits (s : Level) (r : ℕ) :=
  Block (RS.Stripes.Row (Fabric.width s+1) (degree s r)) (checks s)
abbrev Index (s : Level) (r : ℕ) := Fin (checks s * RS.width (degree s r))

def cell (x : Index s r) := finProdFinEquiv.symm x
def lane (j : Fin (Fabric.width s+1)) (x : Index s r) :=
  finProdFinEquiv (j,(cell x).2)

def get (t : HeaderBits s r) (x : Index s r) (j : Fin (Fabric.width s+1)) :=
  t (cell x).1 (lane j x)

def set (t : HeaderBits s r) (x : Index s r) (j : Fin (Fabric.width s+1)) (b : Bool) :
    HeaderBits s r :=
  fun i k => if i = (cell x).1 ∧ k = lane j x then b else t i k

theorem update (t : HeaderBits s r) (x y : Index s r) (j k : Fin (Fabric.width s+1))
    (b : Bool) : get (set t x j b) y k = if y = x ∧ k = j then b else get t y k := by
  have iff : ((cell y).1 = (cell x).1 ∧ lane k y = lane j x) ↔ y = x ∧ k = j := by
    constructor
    · rintro ⟨a,c⟩
      obtain ⟨e,f⟩ := Prod.mk.inj (finProdFinEquiv.injective c)
      exact ⟨finProdFinEquiv.symm.injective (Prod.ext a f),e⟩
    rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  simp only [get,set,iff]

def Room (s : Level) (r : ℕ) :=
  Binary.width s.next + (Physical.slots s).utility + 1 ≤ checks s * RS.width (degree s r)

variable (ok : Scale s.plan r) (room : Room s r)

def header (room : Room s r) (t : HeaderBits s r) : LetterRead.HeadWord s (Physical.slots s) :=
  fun i => get t (Fin.castLE room i) (Fin.last _)

def store (room : Room s r) (b : Bool) (t : HeaderBits s r) :=
  set t (Fin.castLE room (Fin.natAdd (Binary.width s.next+(Physical.slots s).utility) 0))
    (Fin.last _) b

theorem writes (b : Bool) (t : HeaderBits s r) :
    LetterRead.draw s (Physical.slots s) (header room (store room b t)) = b := by
  rw [LetterRead.draw,header,store,update,ite_eq_left ⟨rfl,rfl⟩]

def location (ok : Scale s.plan r) (q : Box s) (i : Fin (Fabric.span s)) : Index s r :=
  ⟨q.val*Fabric.span s+i.val,by
    rw [Height.width s ok,←Height.even s ok]
    have e := Nat.mul_le_mul_right (Fabric.span s) q.isLt
    rw [Nat.succ_mul] at e
    exact (Nat.add_lt_add_left i.isLt _).trans_le e⟩

def drawer (ok : Scale s.plan r) (t : HeaderBits s r) (q : Box s) :=
  Fabric.gather s fun i b => get t (location ok q i) b.castSucc

theorem drawer_kept (b : Bool) (t : HeaderBits s r) (q : Box s) :
    drawer ok (store room b t) q = drawer ok t q := by
  unfold drawer
  apply congrArg (Fabric.gather s)
  funext i k
  rw [store,update,ite_eq_right (fun z => (Fin.castSucc_ne_last k) z.2)]

end Ribbon
end
end Gacs.Paper.Frontier
