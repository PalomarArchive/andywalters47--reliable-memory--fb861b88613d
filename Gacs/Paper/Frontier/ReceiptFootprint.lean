module

public import Gacs.Paper.Frontier.ReceiptVoyage

/-! §§10,18.1. A live member supplies actual old address and tag bits at every floor, including bottom masking. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
open Caller Caller.Field
variable {s : Level} {n : ℕ}

theorem faceStamp {b : ℕ} (q : Ten.Input (Live.Cell s b)) (r : Bool)
    (live : (q.side r).raw.2.kind = .member) :
    ((Live.looks q).side r).head.addr = (q.side r).raw.2.core.val.addr.val ∧
      ((Live.looks q).side r).old = (q.side r).scalar := by
  let y := (q.side r).raw
  have yes : y.2.kind.live := by unfold y; rw [live]; trivial
  have same : (Control.masked (Live.ports q Live.Cell.raw)).side r = y :=
    ite_eq_left yes
  let see (z : Control.S s) := examine (q.side r) z (decide z.2.kind.live)
  change (see ((Control.masked (Live.ports q Live.Cell.raw)).side r)).head.addr = _ ∧
    (see ((Control.masked (Live.ports q Live.Cell.raw)).side r)).old = _
  rw [same]
  unfold see
  rw [decide_eq_true yes]
  exact ⟨rfl,rfl⟩

theorem footprint (P : Tower) (arg : Caller.Source P) (r : Bool)
    (live : (P.cell 0 (arg.side r)).2.kind = .member) :
    let v := (Caller.Field.portsAt P 0 arg).side r
    v.head.addr = (P.cell 0 (arg.side r)).2.core.val.addr.val ∧
      v.old.rack = (Caller.bank P 0 (arg.side r)).rack := by
  dsimp only
  have e : (arg.side r).2 = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    erw [Tower.cell,ite_eq_left bad] at live
    exact (show (Kind.vac : Kind) ≠ .member by decide) live
  erw [Tower.cell,e] at live
  erw [Tower.cell,Caller.bank,e]
  let q := neighborhood P.low (Caller.triple P arg)
  let u := Physical.old q
  have q₀ : q.side r = siteLetter P.low (arg.side r).1 := by cases r <;> rfl
  have l : (q.side r).1.2.kind = .member := by rw [q₀];exact live
  have h := faceStamp u r l
  have yes : (q.side r).1.2.kind.live := by rw [l]; trivial
  have side : (u.side r).scalar = Physical.memory (siteLetter P.low (arg.side r).1).2 := by
    change Physical.memory (if (q.side r).1.2.kind.live then (q.side r).2 else _) = _
    rw [ite_eq_left yes,q₀]
  rw [side] at h
  refine ⟨h.1.trans ?_,congrArg Memory.rack h.2⟩
  change (q.side r).1.2.core.val.addr.val = _
  rw [q₀]; rfl

theorem upperprint (P : Tower) (arg : Ten.Input (P.floor (n+1)).S) (r : Bool)
    (live : (P.cell (n+1) (arg.side r)).2.kind = .member) :
    let v := (Caller.Field.portsAt P (n+1) arg).side r
    v.head.addr = (P.cell (n+1) (arg.side r)).2.core.val.addr.val ∧
      v.old.rack = (Caller.bank P (n+1) (arg.side r)).rack := by
  let x := upper P n arg
  let q := input x.blur
  obtain ⟨hue,e⟩ := Caller.upper_member arg r live
  have c : (q.side r).raw.2.kind = .member := by
    have d : (q.side r).raw.2 = (x.blur.data.side r).2.1 := by cases r <;> rfl
    rw [d,e]
    exact live
  have h := faceStamp q r c
  refine ⟨h.1.trans ?_,(congrArg Memory.rack h.2).trans ?_⟩
  · have d : (q.side r).raw.2 = (x.blur.data.side r).2.1 := by cases r <;> rfl
    rw [d,e]; rfl
  let aux (z : Upper.Raw (P.lev n) (P.slots n)) :=
    Nat.ofBits (((P.slots n).bus (P.lev n)).utilityOfAux z.2.2)
  let center (z : Upper.Raw (P.lev n) (P.slots n)) :=
    Store.load (P.lev (n+1)) (fun _ _ => false)
      (Table.high Access.Local (aux z) / Boot.base x / Boot.base x)
  have back : (q.side r).scalar.rack = (center (x.blur.data.side r)).rack := by
    cases r <;> rfl
  rw [back,e];rfl

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

