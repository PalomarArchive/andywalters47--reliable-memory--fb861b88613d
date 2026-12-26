module

public import Gacs.Paper.Gap15.ClockVoteSound

/-! G · §§13.2, 20.4 → §20.2. If an incorrect value reaches a verified exterior, the earliest entry requires a real §13.2 grant with no matching above-Process exterior donor. The test concerns geometry, age and the two counters. It assumes no donor vote or final bit. -/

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


variable {panel : Panel j} {scar : ℕ → Prop}

structure Outside (j : Stage p e) (panel : Panel j) (o : ℤ)
    (a b : Time) (d : Bool) (scar : ℕ → Prop) : Prop where
  width : ∀ {i k}, scar i → scar k → k < i + delta
  sites : ∀ k < j.s.Q, ¬scar k →
    VerifiedSite j panel (Nineteen.place j.s o k) a b d

def inward (j : Stage p e) (o : ℤ) (x : ℤ) (u : Time) (side : Bool) (scar : ℕ → Prop) :=
  ∃ l < j.s.Q, ¬scar l ∧
    (j.inputAt x u).side side = j.cell (j.h (Nineteen.place j.s o l) u) ∧
    j.s.process < ageAt j (Nineteen.place j.s o l) u

def leak (j : Stage p e) (o : ℤ) (a b : Time) (scar : ℕ → Prop) (d : Bool) :=
  ∃ i < j.s.Q, ¬scar i ∧ ∃ u ∈ Set.Ioc a b,
    let x := Nineteen.place j.s o i
    ∃ v ≤ b, ∃ bad, bad ≠ d ∧ Transfer j x u v bad ∧
      ∃ side, Control.grantsBit (j.inputAt x u) Control.doomTrack side ∧
        ((j.inputAt x u).side side).2.core.val.doomed = bad ∧ ¬inward j o x u side scar

theorem breach (law : readsFrom j panel) (data : Outside j panel o a b d scar)
    (on : k < j.s.Q) (off : ¬scar k) (bad : (stateRow j.r j.h o b k).doomed ≠ d) :
    leak j o a b scar d := by
  let out := (stateRow j.r j.h o b k).doomed
  have site := data.sites k on off
  have found : arrived j (Nineteen.place j.s o k) b out := ⟨site.high,rfl⟩
  obtain ⟨t,⟨start,stop⟩,i,loc,outside,got,none⟩ :=
    earliest (active:=fun i => ¬scar i) (fun i h g => (data.sites i h g).low)
      on off site.run.first found
  let x := Nineteen.place j.s o i
  have good := data.sites i loc outside
  have short : MemberRun j.A x a t := ⟨j.ground,start.le,
    fun _ h => good.run.live _ ⟨h.1,h.2.trans stop⟩,fun _ h => good.run.tests _ ⟨h.1,h.2.trans stop⟩⟩
  have pick := record law short (fun _ h => good.safe _ ⟨h.1,h.2.trans stop⟩)
    (fun _ h => good.early _ ⟨h.1,h.2.trans_le stop⟩) good.low got.1
  have eq : bit j x t = out := got.2
  rw [eq] at pick
  rcases pick with vote|⟨u,v,lo,hi,copy⟩
  · exact (bad (vote.agree (fun l m left right => good.good l m left (right.trans stop)))).elim
  have ut := copy.call.before.trans_le hi
  obtain ⟨side,grant,read⟩ := copy.backed
  refine ⟨i,loc,outside,u,⟨lo,ut.le.trans stop⟩,v,hi.trans stop,out,bad,copy,side,grant,read,?_⟩
  rintro ⟨l,ll,outer,contact,age⟩
  rw [contact] at read
  exact none l ll outer u ⟨lo.le,ut⟩ ⟨age,read⟩

end Ballot
end Stage

end
end Gacs.Paper.Frontier
