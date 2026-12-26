module

public import Gacs.Paper.Gap15.ClockVoteBody

/-! G · §§13.2, 20.4 → §20.2. Among all above-Process occurrences of a retirement value in a fresh strip, choose the first physical date across the finite colony. No simultaneous update convention is required. -/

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


def arrived (j : Stage p e) (x : ℤ) (t : Time) (d : Bool) :=
  j.s.process < ageAt j x t ∧ bit j x t = d

theorem earliest {active : ℕ → Prop} (early : ∀ i < j.s.Q, active i → ageAt j (Nineteen.place j.s o i) a + 1 < j.s.process)
    (on : k < j.s.Q) (flag : active k) (ab : a ≤ b) (seen : arrived j (Nineteen.place j.s o k) b d) :
    ∃ t ∈ Set.Ioc a b, ∃ i < j.s.Q, active i ∧ arrived j (Nineteen.place j.s o i) t d ∧
      ∀ l < j.s.Q, active l → ∀ u ∈ Set.Ico a t, ¬arrived j (Nineteen.place j.s o l) u d := by
  let atSite := Nineteen.place j.s o
  let hits := {v : Time | a < v ∧ v ≤ b ∧ ∃ i < j.s.Q, active i ∧
    switch j.h (atSite i) v ∧ arrived j (atSite i) v d}
  have finite : hits.Finite := by
    apply (Set.finite_iUnion (fun i : Fin j.s.Q =>
      j.ground.regular.finite (atSite i.val) b)).subset
    rintro t ⟨_,stop,i,loc,_,sw,_⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,loc⟩,stop,sw⟩
  have earlier (i) (loc : i < j.s.Q) (yes : active i) (t) (start : a ≤ t)
      (stop : t ≤ b) (h : arrived j (atSite i) t d) : ∃ v ∈ hits, v ≤ t := by
    have cold : ¬arrived j (atSite i) a d :=
      fun g => g.1.asymm (Nat.lt_trans (Nat.lt_succ_self _) (early i loc yes))
    obtain ⟨v,lo,hi,sw,actual,_⟩ := firstExit (x:=atSite i)
      (P:=fun y => ¬(j.s.process < (j.A.F y).age.val ∧ (j.A.F y).doomed = d))
      j.ground.regular.right j.ground.regular.finite start cold (not_not.mpr h)
    exact ⟨v,⟨lo,hi.trans stop,i,loc,yes,sw,not_not.mp actual⟩,hi⟩
  obtain ⟨t,hit,_⟩ := earlier k on flag b ab le_rfl seen
  have many : finite.toFinset.Nonempty := ⟨t,finite.mem_toFinset.mpr hit⟩
  obtain ⟨lo,hi,i,loc,yes,_,got⟩ := finite.mem_toFinset.mp (Finset.min'_mem _ many)
  refine ⟨_,⟨lo,hi⟩,i,loc,yes,got,?_⟩
  rintro l ll activeL u ⟨au,uv⟩ prev
  obtain ⟨w,g,m⟩ := earlier l ll activeL u au (uv.le.trans hi) prev
  exact uv.not_ge ((Finset.min'_le _ _ (finite.mem_toFinset.mpr g)).trans m)

end Ballot
end Stage

end
end Gacs.Paper.Frontier
