module

public import Gacs.Paper.Uniform.LiveInk
public import Gacs.Paper.Uniform.LivePassStable

/-! §19.5 → the clean Finish. The old Util and two Retrieved
words and the two latch bits determine every old evaluation pin.
No intermediate scratch, computed bit or decision is supplied. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s}

abbrev start (v : Literal p m) (d : Seed s) (x i : ℤ) :=
  line v d x i (date s.next i s.next.compute)

/-- Three physical bits at the first Compute call, on the
narrow information positions of the systematic code only. -/
structure Ready (z : Sample) (i : ℕ) (a : Thread) : Prop where
  home : i ≤ z.trailer → a 2 = Upper.readBit (Desk.narrow z.data.center) i
  left : i ≤ z.trailer → a 4 = Upper.readBit (Desk.narrow (z.data.side false)) i
  right : i ≤ z.trailer → a 6 = Upper.readBit (Desk.narrow (z.data.side true)) i
  adj : ∀ j, a (Ribbon.adj j) = z.data.adjacent j

theorem stored (k : ℕ) (h : Ribbon.stored k = true) (t : ℕ) :
    line v d x i t k = (memory .center (d.site v x t i).blur).narrow k := by
  rw [line,lines,feed,ite_eq_left h]
  rfl

theorem observed {t : ℕ} {k : ℕ} {z : Sample}
    (a : Ready z k (start v d x i)) (b : Wired (start v d x i) (line v d x i t)) :
    decoded z k (Desk.plain (d.site v x t i).blur) := by
  constructor
  · intro j h
    fin_cases j
    · exact (stored 16 (by decide) _).symm.trans (b.left.trans (a.left h))
    · exact (stored 18 (by decide) _).symm.trans (b.center.trans (a.home h))
    exact (stored 20 (by decide) _).symm.trans (b.right.trans (a.right h))
  funext j
  cases j
  · exact (stored 133 (by decide) _).symm.trans (b.negative.trans (a.adj false))
  exact (stored 134 (by decide) _).symm.trans (b.positive.trans (a.adj true))

theorem readTwice {root : Turn.seat s.next x = 0}
    (fund : Funded v (task y)) (ok : Table.clean (task y)) (alive : Boot.live (task y))
    (ink : Inked (task y) d.paint)
    (h : ∀ i : Fin (task y).q, Flow ⟨s.next,i.val,p.setup⟩ (line v d x i.val) ∧
      Ready (task y) i.val (start v d x i.val)) :
    TwoReads v d root y := by
  refine ⟨fund,ok,Kept.of_live alive,2,?_⟩
  intro r g t i a b
  have q : r.val < 2 := by omega
  have within : Wave.inside s.next i.val :=
    ⟨by omega,Int.ofNat_lt.mpr (i.isLt.trans fund.narrow)⟩
  exact painted root within (early_ink fund.quarter.1 within b) (Int.toNat_natCast _)
    (observed (h i).2 ((h i).1.connected q a b)) ink

end
end Gacs.Paper.Uniform.Live.Systematic
