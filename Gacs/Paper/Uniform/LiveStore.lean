module

public import Gacs.Paper.Uniform.LiveDigits

/-! I → F. Serialize the actual Live registers. The original
fixed Cpt/decision panel is not counted or stored twice.
A fresh read gets that panel from the fixed low alphabet. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Store
open Twelve
open Digits
local infixr:65 " ⋄ " => Digits.both
variable (s : Level)

def digits := Nat.clog 2 s.U
def wide := (simulated s 0).orderBits
def number := bits (digits s)
def order := bits (wide s)

def header : Digits Stamp :=
  (number s ⋄ number s ⋄ number s ⋄ flag ⋄ flag).via
    (fun x => (x.origin,x.target,x.posted,x.flag,x.adj))
    (fun (o,t,a,f,j) => ⟨o,t,a,f,j⟩)
    (by intro x; rfl)

def rack : Digits Rack :=
  let L := (header s).optional
  let v : Digits (Field → Letter) := (L ⋄ L ⋄ L ⋄ L ⋄ L).via
    (fun f => (f .age,f .doomed,f .newborn,f .util,f .pay))
    (fun (a,b,c,d,e) f => match f with
      | .age => a
      | .doomed => b
      | .newborn => c
      | .util => d
      | .pay => e) (by intro x; funext f; cases f <;> rfl)
  v.pair.pair

def heard : Digits Heard :=
  ((number s).optional ⋄ flag ⋄ flag ⋄ flag ⋄ number s).via
    (fun x => (x.age,x.adj,x.doomed,x.newborn,x.atAge))
    (fun (a,j,d,n,t) => ⟨a,j,d,n,t⟩)
    (by intro x; rfl)

def latch : Digits Latch :=
  (flag ⋄ (heard s).pair).via (fun x => (x.receiving,x.port))
    (fun p => ⟨p.1,p.2⟩) (by intro x; rfl)

abbrev Data := Bool × Latch × Rack × (Bool → Letter) ×
  (Fin 3 → Bool) × ℕ × ℕ × ℕ × Bool × Bool × (Fin Ribbon.count → Bool)

def format : Digits Data :=
  flag ⋄ latch s ⋄ rack s ⋄ (header s).optional.pair ⋄ flag.array 3 ⋄
    order s ⋄ order s ⋄ order s ⋄ flag ⋄ flag ⋄ flag.array Ribbon.count

def strip (m : Memory) : Data :=
  (m.fresh,m.latch,m.rack,m.courier,m.votes.command,m.votes.joined,
    m.votes.broadcast,m.votes.order,m.retained,m.drawn,fun i => m.narrow i.val)

def replace (p : Panel) (v : Data) : Memory :=
  let (a,b,c,d,e,f,g,h,i,j,t) := v
  ⟨a,b,c,d,⟨p,e,f,g,h⟩,i,j,fun k => if y : k < Ribbon.count then t ⟨k,y⟩ else false⟩

def size := (format s).size
def store (m : Memory) := (format s).put (strip m)
def load (p : Panel) (n : ℕ) := replace p ((format s).get (n%2^size s))

theorem fits (m : Memory) : store s m < 2^size s := (format s).fits _

theorem restore (m : Memory) (h : (format s).ok (strip m))
    (empty : ∀ i, Ribbon.count ≤ i → m.narrow i = false) :
    load s m.votes.localBits (store s m) = m := by
  rw [load,Nat.mod_eq_of_lt (fits _ _),store,(format s).read _ h]
  have f : (fun k => if _ : k < Ribbon.count then m.narrow k else false) = m.narrow := by
    funext k
    split
    · rfl
    exact (empty k (by omega)).symm
  cases m with
  | mk a b c d v i j t =>
    cases v
    unfold strip replace
    dsimp only at f ⊢
    rw [f]

theorem width : size s = 217 + 70*digits s + 3*wide s := by
  simp only [size,format,rack,latch,heard,header,number,order,Digits.pair,Digits.both,
    Digits.via,Digits.flag,Digits.bits,Digits.array,Digits.optional,Ribbon.count]
  omega

end Gacs.Paper.Uniform.Live.Store
