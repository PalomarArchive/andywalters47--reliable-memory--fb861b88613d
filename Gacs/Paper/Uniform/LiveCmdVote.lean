module

public import Gacs.Paper.Uniform.LiveCmdDates

/-! §19.6. The command coordinates come from the upper
interpreter's actual answer, with one entire round arbitrary.
No later inactive call, including a neighbor's Process call,
can overwrite a previously captured correct digit. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}


def intended (v : Literal p m) (y : Triple s) :=
  Nat.ofBits (((task y).slots.bus (task y).bottom).order (answer (machine v) (task y)))

theorem intended_fits : intended v y < 2^Store.wide s.next :=
  Nat.ofBits_lt_two_pow _

variable {r : Fin 3} (b : Funded v (task y))
    (u : Inputs (d.trace v y root) r) {j : ℕ} (digit : j < Store.wide s.next)

include b u digit in
theorem sourceOrder :
    terminal (d.trace v y root) (gather s.next r) (mouth s.next+(j:ℤ)) =
      (intended v y).testBit j := by
  let z := task y
  let i : Fin z.q := Fin.natAdd z.trailer (Fin.natAdd 3
    (⟨j,digit⟩ : Fin (Store.wide s.next)))
  have k : 1+(i.val:ℤ) = mouth s.next+(j:ℤ) := by
    change 1+((Binary.width s.next.next + utility s.next.next + (3+j):ℕ):ℤ) = _
    unfold mouth payloadStart
    omega
  obtain ⟨e,f⟩ := settle _ r b.quarter.1
  have a := congrFun ((d.trace v y root).output r b u _
    e (le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) f))) i
  change (current (((d.trace v y root).row (gather s.next r) (1+(i.val:ℤ))).blur)).bit =
    answer (machine v) z i at a
  rw [k] at a
  exact a.trans (Nat.testBit_ofBits_lt
    ((z.slots.bus z.bottom).order (answer (machine v) z)) j digit).symm

namespace Colonies
variable (h : Colonies v d)
include h

include b u digit in
/-- The source digit of a good round, at every call of that round. -/
theorem digitAt {t : ℕ} (lo : gather s.next r ≤ t) (hi : t ≤ finalBound s.next)
    (blk : count s.next (mouth s.next+(j:ℤ)) t < origin s.next r + Eval.span s.next) :
    terminal (d.trace v y root) t (mouth s.next+(j:ℤ)) = (intended v y).testBit j := by
  have a : inside s.next (mouth s.next+(j:ℤ)) := commandSite b (slotRange _ digit)
  have c := d.kept v y root (finalReach _) h.lasts
  exact (c.steady a lo hi blk).trans (sourceOrder b u digit)

include b u digit in
theorem captured {t : ℕ} (after : gather s.next r < t) (byEnd : t ≤ finalBound s.next) :
    (d.ballot v x t (mouth s.next+(j:ℤ))).command r =
      (intended v y).testBit j := by
  let i := (mouth s.next:ℤ)+(j:ℤ)
  let w := d.trace v y root
  have a : inside s.next i := commandSite b (slotRange _ digit)
  have c := d.kept v y root (finalReach _) h.lasts
  have fresh (n : ℕ) (lo : gather s.next r ≤ n) (hi : n < finalBound s.next)
      (op : openAt w r n i) :
      (d.ballot v x (n+1) i).command r = (intended v y).testBit j := by
    have g := block _ _ _ (w.level n i a) (c.age n hi i a (by change 65*s.next.Q ≤ n;unfold gather at lo;omega)) op
    rw [Seed.digitStep (h.lasts _ hi) b root r i,ite_eq_left op]
    exact (c.steady a lo hi.le g).trans (sourceOrder b u digit)
  change (d.ballot v x t i).command r = _
  induction t, after using Nat.le_induction with
  | base =>
    apply fresh _ le_rfl byEnd
    apply c.collecting a le_rfl _ b
    have q := (stages s.next).1
    change gather s.next r < gather s.next r + s.next.Q
    omega
  | succ n lo ih =>
    by_cases op : openAt w r n i
    · exact fresh n (by omega) byEnd op
    rw [Seed.digitStep (h.lasts _ byEnd) b root r i,ite_eq_right op]
    exact ih (by omega)

include digit in
theorem voted (reads : TwoReads v d root y) {t : ℕ}
    (after : suffixAt s.next ≤ t) (byEnd : t ≤ finalBound s.next) :
    elect (d.ballot v x t (mouth s.next+(j:ℤ))).command = (intended v y).testBit j := by
  obtain ⟨bad,g⟩ := reads.two
  have e (k : Fin 3) (n : k ≠ bad) :
      (d.ballot v x t (mouth s.next+(j:ℤ))).command k = (intended v y).testBit j :=
    h.captured reads.cost (g k n) digit ((Nat.lt_succ_of_le (gatherEnd s.next k)).trans_le after) byEnd
  let q := (d.ballot v x t (mouth s.next+(j:ℤ))).command
  have f : elect q = Eval.count q := by
    unfold elect majority Eval.count Nine.vote
    cases q 0 <;> cases q 1 <;> cases q 2 <;> rfl
  exact f.trans (Eval.two q _ bad e)

end Colonies

end
end Gacs.Paper.Uniform.Live.Desk.Wave

