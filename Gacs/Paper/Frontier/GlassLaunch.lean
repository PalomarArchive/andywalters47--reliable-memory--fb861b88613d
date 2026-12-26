module

public import Gacs.Paper.Frontier.GlassEmbed

/-! §§18, 19.5. The codeword and bare-latch assumptions have a joint witness for every upper row, including any choice of unrelated wide initial state or supplied coins. -/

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

theorem startEmpty (v : Literal p m) (tape : ℤ → Thread) (b : Bool)
    (coins : ℕ → ℤ → Bool) (spare : Extra s) {y : Wave.Triple s}
    (cost : Funded v (task y)) (mode : p.mode = .guarded) :
    EmptyMail v (provision s (fun k => {narrow := tape k}) b coins spare) := by
  refine ⟨⟨y,cost⟩,mode,rfl,?_,?_⟩
  · intro x _ i _ k l f
    rw [recalled,Store.stamp]
    intro w h
    cases h
  intro x _ i _
  rw [recalled,Store.heard_back]
  apply Store.valid_latch
  · intro k
    change 0 < s.next.U
    have := stages s.next
    omega
  intro k j h
  cases h

variable (v : Literal p m) (ok : Scale P.plan r) (u : UpperRow (P.lev n)) (b : Bool)
    (coins : ℕ → ℤ → Bool) (spare : Extra (P.lev n))

theorem populated :
    intact P n v (enter (P:=P) (n:=n) ok u b coins spare) u 0 ok := by
  intro x root
  apply installed
  intro g k
  let s := P.lev (n+1)
  let i := Scalar.index s g.val k.val
  let j := Slot.box Slot.util (Scalar.rail s g)
  have a : i < s.Q := Scalar.inside ok g k
  have h : j < Live.Ribbon.count := by
    unfold j; cases Scalar.rail s g <;> decide
  have loc : Turn.seat s (x+i) = i :=
    Seed.position (s:=P.lev n) root ⟨by omega, Int.ofNat_lt.mpr a⟩
  erw [atWindow P n v _ x 0 _ a,enter,inStore _ _ _ _ _ x i j h]
  rw [part,loc,add_sub_cancel_right,Int.toNat_natCast]
  exact position ok _ g k

theorem started (cost : ∀ y : Wave.Triple (P.lev n), Funded v (task y))
    (mode : p.mode = .guarded) :
    EmptyMail v (enter (P:=P) (n:=n) ok u b coins spare) :=
  startEmpty v (fun k => (part (P:=P) (n:=n) ok u k).narrow) b coins spare
    (cost (Systematic.triple u 0)) mode


end Ribbon
end
end Gacs.Paper.Frontier

