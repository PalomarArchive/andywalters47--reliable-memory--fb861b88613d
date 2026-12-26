module

public import Gacs.Paper.Frontier.GlassInit
public import Gacs.Paper.Uniform.LiveParityReads

/-! §19.5. Intact pre- and postconditions are properties of the actual scalar ribbons. No condition on old inactive scratch or on payload words. -/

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

def loaded {p : Access.Plan} {m : ℕ} (v : Literal p m) (d : Seed s) (u : UpperRow s) (t : ℕ) :=
  ∀ x, Turn.seat s.next x = 0 → ∀ i : Draw.Strip s,
    (d.memo v x t i.val).narrow 2 = Desk.narrow (u x) i

variable {P : Tower} {n : ℕ} {p : Access.Plan} {m : ℕ} {v : Literal p m}
  {d : Seed (P.lev n)} {x : ℤ} {u : UpperRow (P.lev n)} {t : ℕ}

def intact (P : Tower) (n : ℕ) (v : Literal p m) (d : Seed (P.lev n))
    (u : UpperRow (P.lev n)) (t : ℕ) (ok : Scale P.plan r) :=
  ∀ x, Turn.seat (P.lev n).next x = 0 →
    encoded (p:=P) (n:=n+1) ok (window P n v d x t) (projecting P n (u x))

theorem supplies {ok : Scale P.plan r} (room : Ribbon.Room (P.lev (n+1)) r)
    (e : intact P n v d u t ok) : loaded v d u t := by
  intro k root i
  have a := exposed room (e k root) i
  have fit : i.val < (P.lev n).next.Q := by
    let s := P.lev (n+1)
    have lo : i.val < checks s * RS.width (degree s r) := lt_of_lt_of_le i.isLt room
    rw [Height.width s ok] at lo
    have le := Nat.mul_le_mul_right (54*s.P) (Nat.le_add_right (checks s) (2*4))
    exact lt_of_lt_of_le lo (le.trans (Height.header s ok))
  erw [atWindow P n v d k t _ fit,projecting,WidthZero.narrow] at a
  exact a

theorem lowBit {s : Level} {d : Seed s} {u : UpperRow s} (h : loaded v d u t)
    (b : Turn.seat s.next x = 0) {i : ℕ} (a : i ≤ Desk.stem Access.fixed s.next) :
    (d.memo v x t i).narrow 2 = Upper.readBit (Desk.narrow (u x)) i := by
  have len : i < Desk.stem Access.fixed s.next+1 := Nat.lt_succ_of_le a
  erw [Upper.readBit,dite_eq_left len]
  exact h x b ⟨i,len⟩


end Ribbon
end
end Gacs.Paper.Frontier

