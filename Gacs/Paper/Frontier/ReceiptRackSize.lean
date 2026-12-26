module

public import Gacs.Paper.Frontier.ReceiptRack

/-! §18.1. Every old label on either lane of the actual lower alphabet fits the store, even at a stale word. Crossing stamps change only the adjacency bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
variable {s : Level}

private theorem stored (m : Rack) (h : (Store.rack s).ok m) (k l : Bool) (f : Live.Field) :
    (Store.header s).optional.ok (m k l f) := by
  have pair {α : Type} (d : Digits α) (x : Bool → α) (e : d.pair.ok x) (b : Bool) :
      d.ok (x b) := by cases b;exact e.1;exact e.2
  have good := pair _ _ (pair _ m h k) l
  cases f
  · exact good.1
  · exact good.2.1
  · exact good.2.2.1
  · exact good.2.2.2.1
  exact good.2.2.2.2

theorem loadBound (s : Level) (p : Panel) (z : ℕ) :
    (Store.rack s).ok (Store.load s p z).rack :=
  ((Store.format s).valid (z % 2^Store.size s)).2.2.1

theorem storedAll (P : Tower) (n : ℕ) (z : (P.floor n).S) (k l : Bool) (f : Live.Field) :
    (Store.header (P.lev n)).optional.ok ((Caller.bank P n z).rack k l f) := by
  cases n with
  | zero =>
    rw [Caller.bank]
    split
    · intro u h
      contradiction
    exact stored _ (loadBound P.low _ _) _ _ _
  | succ n =>
    let x := Seventeen.Turn.Powered.view (s:=P.lev n) (a:=P.slots n) (fun _ => z) 0
    exact stored _ (loadBound (P.lev (n+1)) (panel .center x) (Live.Access.inner .center x)) _ _ _

theorem acrossBound {z : Live.Letter} (h : (Store.header s).optional.ok z) (e : Edge) :
    (Store.header s).optional.ok (z.map (stamped e)) := by
  intro a eq
  obtain ⟨b,rfl,rfl⟩ := Option.map_eq_some_iff.mp eq
  have p := h _ rfl
  cases e <;> exact ⟨p.1,p.2.1,p.2.2.1,trivial,trivial⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

