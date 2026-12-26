module

public import Gacs.Paper.Gap15.ClockRepeatWord

/-! G · §16.4 → §20.2. An ordinary clock separated from the terminal band by four thousand colony widths leaves room for the full warm-up before the first late reading. The bound counts actual writes. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


open Fifteen Gap15

def openAge (o : ℤ) (k : ℕ) (v : Time) :=
  (stateRow j.r j.h o v k).age.val + 4000*j.s.Q < j.s.U

theorem openAge.early (h : j.openAge o k v) : j.belowAt o k v := by
  unfold openAge at h
  unfold belowAt
  omega

namespace BodyStrip
variable {j : Stage p e} (r₀ : j.BodyStrip o a b k)

include r₀

theorem reached (date : a+j.s.high ≤ b)
    (start : j.openAge o k (a+j.s.high))
    (high : ¬j.belowAt o k b) :
    a + (lead j.s:Time)*j.s.high ≤ b := by
  have on := Nat.lt_of_succ_lt r₀.inside.2
  let x := Nineteen.place j.s o k
  have run : MemberRun j.A x (a+j.s.high) b :=
    ⟨j.ground,date,fun v h => ((r₀.rows v ⟨le_self_add.trans h.1,h.2⟩).2.2 _ on).2,
      fun v h => r₀.safe _ on _ ⟨le_self_add.trans h.1,h.2⟩⟩
  by_contra! short
  have drift := j.body_drift (n:=lead j.s) run
    (short.le.trans (add_le_add_left le_self_add _))
    (fun _ h => (r₀.before_cut on h.1 h.2).2)
  change (stateRow j.r j.h o b k).age.val ≤
    (stateRow j.r j.h o (a+j.s.high) k).age.val + 2*lead j.s+2 at drift
  have q := (stages j.s).1
  unfold lead at drift
  unfold belowAt at high
  unfold openAge at start
  omega

end BodyStrip

theorem find_high (init : j.openAge o k a)
    (last : ∃ u ∈ Set.Icc a b, ¬j.belowAt o k u) :
    ∃ v, a < v ∧ v ≤ b ∧ ¬j.belowAt o k v ∧ ∀ t ∈ Set.Ico a v, j.belowAt o k t := by
  obtain ⟨u,lo,high⟩ := last
  let P := fun z => (j.r.state z).age.val + j.s.Q < j.s.U
  obtain ⟨v,av,vu,_,exit',prev⟩ := firstExit (P:=P) (x:=Nineteen.place j.s o k)
    j.ground.regular.right j.ground.regular.finite lo.1 init.early high
  exact ⟨v,av,vu.trans lo.2,exit',fun t h => prev t h.1 h.2⟩

end Stage

end
end Gacs.Paper.Frontier
