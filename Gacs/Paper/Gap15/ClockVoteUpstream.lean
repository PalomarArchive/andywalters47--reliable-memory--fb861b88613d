module

public import Gacs.Paper.Gap15.ClockVoteFirst
public import Gacs.Paper.Gap15.ClockFieldPort

/-! G · §§13.2, 20.4 → §20.2. The actual donor of a post-Process retirement transfer on a coherent member row must already carry that bit above Process. The age gap is at most one, smaller than Δ. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}


theorem upstream (on : k < j.s.Q) (row : Nineteen.members j.r j.h o u)
    (g : guard j.M j.h (Nineteen.place j.s o k) u true)
    (p : Transfer j (Nineteen.place j.s o k) u v d) :
    ∃ l < j.s.Q, (k+1=l ∨ l+1=k) ∧ arrived j (Nineteen.place j.s o l) u d := by
  obtain ⟨side,grant,eq⟩ := p.backed
  obtain ⟨l,loc,near,contact⟩ := j.field_neighbor on row.cohort g side grant.1
  have edge : k+1=l ∨ l+1=k := by split at near <;> tauto
  have dist := pitch_distance (s:=j.s) (n:=1) row.2.1 loc k on (by omega) (by omega)
  change ageAt j (Nineteen.place j.s o k) u ≤ ageAt j (Nineteen.place j.s o l) u + 1 at dist
  have close := p.phase
  have past := p.prior
  unfold Control.steady delta at close
  rw [contact] at eq
  exact ⟨l,loc,edge,by omega,eq⟩

/-- The first appearance of either bit above Process is a real direct
write. All intervals may end inside a dwell or at a simultaneous switch. -/
theorem first_source (strip : j.RimStrip o a b m)
    (early : ∀ k < j.s.Q, ageAt j (Nineteen.place j.s o k) a + 1 < j.s.process)
    (time : a+j.s.high ≤ b) (on : k < j.s.Q)
    (seen : arrived j (Nineteen.place j.s o k) b d) :
    ∃ i < j.s.Q, selected j (Nineteen.place j.s o i) a b d := by
  obtain ⟨t,⟨start,stop⟩,i,loc,_,got,none⟩ :=
    earliest (active:=fun _ => True) (fun i h _ => early i h) on trivial (le_self_add.trans time) seen
  let x := Nineteen.place j.s o i
  have run := column strip loc time
  have short : MemberRun j.A x a t := ⟨j.ground,start.le,
    fun _ h => run.live _ ⟨h.1,h.2.trans stop⟩,fun _ h => run.tests _ ⟨h.1,h.2.trans stop⟩⟩
  have pick := traverse short (fun _ h => notCut strip loc time _ ⟨h.1,h.2.trans stop⟩)
    (fun _ h => notLast strip loc _ ⟨h.1,h.2.trans_le stop⟩)
    (Nat.lt_trans (Nat.lt_succ_self _) (early _ loc)) got.1
  have eq : bit j x t = d := got.2
  rw [eq] at pick
  rcases pick with ⟨u,v,lo,hi,source⟩|⟨u,v,lo,hi,copy⟩
  · exact ⟨i,loc,u,v,lo,hi.trans stop,source⟩
  have ut := copy.call.before.trans_le hi
  have within := show u ∈ Set.Icc a b from ⟨lo.le,ut.le.trans stop⟩
  obtain ⟨l,ll,_,prior⟩ := upstream loc (strip.rows _ within) (run.tests _ within) copy
  exact (none l ll trivial u ⟨lo.le,ut⟩ prior).elim

end Ballot
end Stage

end
end Gacs.Paper.Frontier
