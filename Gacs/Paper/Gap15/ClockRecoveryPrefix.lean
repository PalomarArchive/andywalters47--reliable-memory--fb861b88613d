module

public import Gacs.Paper.S17.RecoveryLong
public import Gacs.Paper.Gap15.ClockVoteTest

/-! G · §17.2 → §20.2. Before a late strike every pitch has the six-width reserve required by the same service lemma as in a short pair. Before thaw use the actual call count from the seed. After thaw use monotonicity back from the cut. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w r₀ : Time} {i : ℕ}


open Gap15 Fifteen



theorem fresh_six (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w) (date : t ∈ Set.Icc (seedAt j.s w) w)
    (core : Core j.s i) : j.beforeEnd e.y i t := by
  have early := core.young (fresh _ date).1 (fresh _ date).2
  have paid := fresh_charge (j:=j) room
  unfold beforeEnd
  omega

theorem before_six (f : funded j.s) (room : 400000000 ≤ j.s.plan.R)
    (fresh : e.freshRow w) (cost : 3*j.s.high ≤ w)
    (r : e.After w b u) (core : Core j.s i)
    (date : t ∈ Set.Icc (seedAt j.s w) b) : j.beforeEnd e.y i t := by
  have strip := e.body f r.run
  have on := Nat.lt_of_succ_lt core.inner.2
  have known := (strip.rows b ⟨le_self_add.trans r.run.2.1,le_rfl⟩).2.1
  have mid := Nat.lt_of_succ_lt strip.inside.2
  have gap := pitch_distance (n:=j.s.Q) known mid i on (by omega) (by omega)
  by_cases late : EarlyStrip.margin j (seedAt j.s w) ≤ t
  · have m := strip.monotone on late date.2 le_rfl
    have young := r.young
    unfold reserveAt at young
    unfold beforeEnd
    omega
  let x := Nineteen.place j.s e.y i
  have sub {v : Time} (h : v ∈ Set.Icc (seedAt j.s w) t) : v ∈ Set.Icc (seedAt j.s w) b :=
    ⟨h.1,h.2.trans date.2⟩
  have run := Ballot.column strip.localize on r.run.2.1
  have part : MemberRun j.A x (seedAt j.s w) t :=
    ⟨j.ground,date.1,fun _ h => run.live _ (sub h),fun _ h => run.tests _ (sub h)⟩
  have growth := j.body_drift (n:=2820) part
    (by rw [Nat.cast_ofNat];exact le_of_not_ge late)
    (fun _ h => Ballot.notCut strip.localize on r.run.2.1 _ (sub h))
  change (stateRow j.r j.h e.y t i).age.val ≤
    (stateRow j.r j.h e.y (seedAt j.s w) i).age.val + 2*2820+2 at growth
  have cold := fresh _ ⟨le_rfl,le_self_add.trans (seed_date cost).le⟩
  have low := core.young cold.1 cold.2
  have paid := fresh_charge (j:=j) room
  have sz := core.size
  unfold beforeEnd
  omega

end Stage.Pending

end
end Gacs.Paper.Frontier
