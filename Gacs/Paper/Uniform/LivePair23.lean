module

public import Gacs.Paper.Uniform.LiveLit23

/-! One early row of the receiver on the clean line. The stored pair, its mark and
the open bit are exactly what the receiver's rule computes from the old row; while
a side listens and hears its lane, both planes copy the lane's own tap. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {n : ℕ}

abbrev tick (v : Literal p m) (d : Seed s) (n : ℕ) (y : ℤ) : ℕ := (d.port v 0 n y).center.here.age

section row
variable (ck : Clocked v d n) {job : Wave.Triple s} (fee : Funded v (task job))
    (md : p.mode = .guarded) {y : ℤ} (young : tick v d n y < s.next.compute)
include ck fee md young

theorem pair_step (j : Bool) :
    Seal23.localPair (d.memo v 0 (n+1) y) j =
      Seal23.receive (d.memo v 0 n y) (Seal23.resetting s.next (tick v d n y))
        (Seal23.listening s.next (tick v d n y)) (Fit23.realTap (d.site v 0 n y).blur) j := by
  have mem := here_member ck y
  have back := (Seed.returned ck 0 y fee).narrow
  obtain ⟨z,w⟩ := written ck fee 0 y
  have lat := early_latch (p:=p) md (z:=(d.site v 0 n y).blur) mem young
  have ad := ((Store.bits_back s.next z (p.call (d.site v 0 n y).blur).effect.mail).2 j)
  rw [← w,lat] at ad
  have low (b : Bool) := (back (Slot.box (Slot.retrieved j) b) (by cases j <;> cases b <;> decide)).trans
    (early_own (p:=p) md (z:=(d.site v 0 n y).blur) mem young (Slot.box (Slot.retrieved j) b))
  have lo := low false
  have hi := low true
  unfold Seal23.localPair
  have eta (q : Seal23.Pair) : q = ⟨q.lo,q.hi,q.adj⟩ := rfl
  rw [eta (Seal23.receive _ _ _ _ j)]
  congr 1
  · refine Eq.trans lo ?_
    cases j <;> rfl
  · refine Eq.trans hi ?_
    cases j <;> rfl

theorem open_step :
    (d.memo v 0 (n+1) y).latch.receiving =
      (if tick v d n y < Seal23.spacing s.next then true else
        ((d.memo v 0 n y).latch.receiving &&
          (!(decide (0 < tick v d n y/Seal23.spacing s.next ∧ tick v d n y/Seal23.spacing s.next ≤ 512) &&
              tick v d n y/Seal23.spacing s.next%16 == 0 &&
              tick v d n y%Seal23.spacing s.next == 4096*s.next.Q+s.next.Q+84*s.next.Q) ||
            Seal23.major5 (d.memo v 0 n y).narrow))) := by
  have mem := here_member ck y
  obtain ⟨z,w⟩ := written ck fee 0 y
  have lat := early_latch (p:=p) md (z:=(d.site v 0 n y).blur) mem young
  have ad := (Store.bits_back s.next z (p.call (d.site v 0 n y).blur).effect.mail).1
  rw [← w,lat] at ad
  exact ad
end row

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
