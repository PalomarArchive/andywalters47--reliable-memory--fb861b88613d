module

public import Gacs.Paper.Frontier.ReceiptRack
public import Gacs.Paper.Frontier.ReceiptPeer

/-! §§10,18.1. The adjacency supplied to the actual mail program on both the physical and simulated floors when the two ports contain members. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen

private theorem looksAdj {s : Level} {b : ℕ} (q : Ten.Input (Live.Cell s b)) (d : Bool)
    (home : q.center.raw.2.kind = .member)
    (peer : (q.side d).raw.2.kind = .member) :
    (Live.looks q).adjacent d = q.adjacent d := by
  have a : q.center.raw.2.kind ≠ .vac := by rw [home]; decide
  have b : (q.side d).raw.2.kind.live := by rw [peer]; trivial
  exact ite_eq_left (And.intro a b)

private theorem lowerAdj (P : Tower) (i : Caller.Source P) (d : Bool)
    (home : (P.cell 0 i.center).2.kind = .member)
    (peer : (P.cell 0 (i.side d)).2.kind = .member)
    (hue : (P.cell 0 i.center).2.core.val.color = (P.cell 0 (i.side d)).2.core.val.color) :
    (Caller.Field.portsAt P 0 i).adjacent d = true := by
  have lift (v : (P.floor 0).S) (h : (P.cell 0 v).2.kind = .member) :
      (siteLetter P.low v.1).1 = P.cell 0 v := by
    have e : v.2 = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      erw [Tower.cell,ite_eq_left bad] at h
      exact (show (Kind.vac : Kind) ≠ .member by decide) h
    erw [Tower.cell,e]
    rfl
  let q := Physical.old (neighborhood P.low (Caller.triple P i))
  have side : ((neighborhood P.low (Caller.triple P i)).side d).1 = P.cell 0 (i.side d) := by
    have eq : (neighborhood P.low (Caller.triple P i)).side d = siteLetter P.low (i.side d).1 :=
      by cases d <;> rfl
    rw [eq]; exact lift _ peer
  have mid : (neighborhood P.low (Caller.triple P i)).center.1 = P.cell 0 i.center := lift _ home
  have b : (q.side d).raw.2.kind = .member := by
    change ((neighborhood P.low (Caller.triple P i)).side d).1.2.kind = _
    rw [side]; exact peer
  have c : q.center.raw.2.kind = .member := by
    change (neighborhood P.low (Caller.triple P i)).center.1.2.kind = _
    rw [mid]; exact home
  refine (looksAdj q d c b).trans (decide_eq_true (.inr ?_))
  change (neighborhood P.low (Caller.triple P i)).center.1.2.core.val.color =
    ((neighborhood P.low (Caller.triple P i)).side d).1.2.core.val.color
  rw [mid,side]; exact hue

private theorem upperAdj (P : Tower) {n : ℕ} (i : Ten.Input (P.floor (n+1)).S) (d : Bool)
    (home : (P.cell (n+1) i.center).2.kind = .member)
    (peer : (P.cell (n+1) (i.side d)).2.kind = .member)
    (adj : (Fourteen.ports (P.floor (n+1)).L i).adjacent d = true) :
    (Caller.Field.portsAt P (n+1) i).adjacent d = true := by
  let x := Caller.upper P n i
  let q := Live.Access.input x.blur
  obtain ⟨hue,e⟩ := Caller.upper_member i d peer
  have c : (q.side d).raw.2.kind = .member := by
    have r : (q.side d).raw.2 = (x.blur.data.side d).2.1 := by cases d <;> rfl
    rw [r,e]
    exact peer
  have joined : i.adjacent d = true := by
    change (if _ then i.adjacent d else false) = true at adj
    split at adj
    · exact adj
    · cases adj
  have near : (x.data.side d).2.1.kind = .member := (Caller.upper_kind i d).trans peer
  have here : q.adjacent d = i.adjacent d := ite_eq_left
    ⟨show i.center.2.1.kind ≠ .vac from (show i.center.2.1.kind = .member from home).trans_ne (by decide),
      show (x.data.side d).2.1.kind ≠ .vac ∧ (x.data.side d).2.1.kind ≠ .latent by rw [near]; decide⟩
  exact (looksAdj q d home c).trans (here.trans joined)

theorem actualAdj (P : Tower) {n : ℕ} (i : Ten.Input (P.floor n).S) (d : Bool)
    (home : (P.cell n i.center).2.kind = .member)
    (peer : (P.cell n (i.side d)).2.kind = .member)
    (hue : (P.cell n i.center).2.core.val.color = (P.cell n (i.side d)).2.core.val.color)
    (adj : (Fourteen.ports (P.floor n).L i).adjacent d = true) :
    (Caller.Field.portsAt P n i).adjacent d = true := by
  cases n with
  | zero => exact lowerAdj P i d home peer hue
  | succ n => exact upperAdj P i d home peer adj

theorem actualLive (P : Tower) {n : ℕ} (i : Ten.Input (P.floor n).S) (d : Bool)
    (peer : (P.cell n (i.side d)).2.kind = .member) :
    ((Caller.Field.portsAt P n i).side d).head.live = true := by
  cases n with
  | zero => exact (Caller.Field.bottomSide P i d peer).1
  | succ n => exact (Caller.Field.upperSide P i d peer).1

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

