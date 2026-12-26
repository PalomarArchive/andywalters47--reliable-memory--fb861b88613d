module

public import Gacs.Paper.Uniform.LiveRestEnd
public import Gacs.Paper.Uniform.LiveRestTransfer

/-! §19.12. The actual synchronized lower line holds through every pre-Finish read and installs the new header at each physical crossing. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Rest
variable {root : Turn.seat s.next x = 0}


variable (h : Colonies v d) (codec : p.codec = wires) (mode : p.mode = .guarded)
    (reads : TwoReads v d root y) (j : Draw.Strip s)

include h root in
theorem late (a : Wave.inside s.next i) (lo : date s.next i s.next.growing ≤ t)
    (hi : t < date s.next i s.next.U) :
    let z := (d.site v x t i).blur
    (current z).head.member = true ∧ idleAge z.s (current z).head.age := by
  have c := (h.sound t (hi.trans (margin _ a)) (Wave.paidSince lo (by have := stages s.next;omega))).clock
  refine ⟨?_,.inr ?_⟩
  · exact decide_eq_true (Seed.member c x i)
  have b : s.next.growing ≤ Wave.count s.next i t ∧ Wave.count s.next i t < s.next.U := by
    unfold date at lo hi; unfold Wave.count; omega
  have eq := (Seed.located c root a).2.trans (Nat.mod_eq_of_lt b.2)
  exact b.1.trans_eq eq.symm

include h codec mode reads

theorem heldUntil (lo : date s.next j.val s.next.growing ≤ t)
    (hi : t < date s.next j.val s.next.U) :
    Proc.word v d x j.val t 8 = Draw.expected v d x y j := by
  induction t,lo using Nat.le_induction with
  | base => exact Proc.atGrow h codec mode reads j
  | succ t l ih =>
    have a := Proc.room reads.cost j
    have b := late (v:=v) (d:=d) (root:=root) h a l (by omega)
    have c := (h.absolute t (by have := margin _ a;omega)).clock
    refine ((Seed.returned c x j.val reads.cost).narrow 8 (by decide)).trans ?_
    exact (held p mode b.1 b.2 reads.cost.ready (notYet (root:=root) h a l hi)).trans (ih (by omega))

theorem installed :
    Proc.word v d x j.val (date s.next j.val s.next.U) 2 = Draw.expected v d x y j := by
  obtain ⟨t,g⟩ : ∃ t, t+1 = date s.next j.val s.next.U := by
    refine ⟨date s.next j.val s.next.U-1,?_⟩
    have := stages s.next;unfold date;omega
  have a := Proc.room reads.cost j
  have lo : date s.next j.val s.next.growing ≤ t := by
    have := stages s.next;unfold date at *;omega
  have b := late (v:=v) (d:=d) (root:=root) h a lo (by omega)
  have c := (h.absolute t (by have := margin _ a;omega)).clock
  rw [← g]
  refine ((Seed.returned c x j.val reads.cost).narrow 2 (by decide)).trans ?_
  exact (transfers p mode b.1 b.2 reads.cost.ready (crossing (root:=root) h a g)).trans
    (heldUntil h codec mode reads j lo (by omega))

end Rest

end
end Gacs.Paper.Uniform.Live.Systematic
