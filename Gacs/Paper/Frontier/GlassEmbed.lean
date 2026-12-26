module

public import Gacs.Paper.Frontier.GlassAct

/-! §19.5. Enter a complete old codeword through the actual binary memory, including all eight high check symbols. The input code is initialized here. The next code is instead produced by the distributed update. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height
variable {s : Level} {r : ℕ}


open Live.Access Live.Desk Live.Desk.Wave Live.Systematic
open RS

variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {u : UpperRow (P.lev n)} {t : ℕ}
open Strong (Word)

def member (s : Level) (r : ℕ) (z : Scalar.Symbols s → Word (RS.width (degree s r)))
    (i b : ℕ) : Bool :=
  let w := RS.width (degree s r)
  if a : i/w < checks s+2*4 then
    if e : i%w < w then
      let g := (⟨i/w,a⟩ : Scalar.Symbols s)
      decide (b = Slot.box Slot.util (Scalar.rail s g)) && z g ⟨i%w,e⟩
    else false
  else false

theorem position (ok : Scale s.plan r) (z : Scalar.Symbols s → Word (RS.width (degree s r)))
    (g : Scalar.Symbols s) (k : Scalar.Bits s r) :
    member s r z (Scalar.index s g.val k.val) (Slot.box Slot.util (Scalar.rail s g)) = z g k := by
  have pos : 0 < RS.width (degree s r) := Nat.zero_lt_of_lt k.isLt
  have offset : Scalar.index s g.val k.val = RS.width (degree s r)*g.val+k.val := by
    exact congrArg (fun w => w*g.val+k.val) (Height.width s ok).symm
  have u := k.isLt
  simp only [member,offset,Nat.mul_add_div pos,Nat.div_eq_of_lt u,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt u,dite_eq_left g.isLt,dite_eq_left u,
    decide_true,Bool.true_and]

def part (ok : Scale P.plan r) (u : UpperRow (P.lev n)) (k : ℤ) : Memory :=
  let s := P.lev (n+1)
  let j := Turn.seat s k
  {narrow := member s r (symbols s ok (projecting P n (u (k-j)))) j.toNat}

def provision (s : Level) (bank : ℤ → Memory) (b : Bool)
    (coins : ℕ → ℤ → Bool) (spare : Extra s) : Seed s :=
  ⟨b,fun k => furnish s (bank k) (spare k),coins,none⟩

def enter (ok : Scale P.plan r) (u : UpperRow (P.lev n)) (b : Bool)
    (coins : ℕ → ℤ → Bool) (spare : Extra (P.lev n)) : Seed (P.lev n) :=
  provision _ (part (P:=P) (n:=n) ok u) b coins spare

variable (v : Literal p m) (bank : ℤ → Memory) (b : Bool)
    (coins : ℕ → ℤ → Bool) (spare : Extra s)

theorem recalled (x i : ℤ) :
    let w := provision s bank b coins spare
    let c := w.site v x 0 i
    w.memo v x 0 i = Store.load s.next (Access.panel .center c)
      (Store.store s.next (bank (x+i))) := by
  intro w c
  have a : Table.data .center c = stash s.next (bank (x+i)) :=
    Systematic.scalar s _ (spare (x+i))
  have f : Access.inner .center c = Store.store s.next (bank (x+i)) := by
    rw [Access.inner,a]; exact Systematic.peel _ _
  exact congrArg (Store.load s.next (Access.panel .center c)) f

theorem inStore (x i : ℤ) (k : ℕ) (small : k < Live.Ribbon.count) :
    ((provision s bank b coins spare).memo v x 0 i).narrow k = (bank (x+i)).narrow k := by
  rw [recalled]
  exact (Store.read_fields s.next
    (Access.panel .center ((provision s bank b coins spare).site v x 0 i))
    (bank (x+i))).2.2.2 _ small

end Ribbon
end
end Gacs.Paper.Frontier

