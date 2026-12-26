module

public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Frontier.CallerCopier

/-! §§16.4,19.11. The actual write of one candidate and the read for the later one are farther apart than the reserve for complete recovery plus a damage interval. Even frozen or reversing calls are included via the monitored column bound. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
variable {h : Fin 3} {d r c q v : Time}
open Live.Caller.Last (scheduled)

theorem gap (v : valid j.s i bit) (lt : l < h) :
    firing j.s l i bit + 4191434 ≤ firing j.s h i bit := by
  have scale : Height.Scale j.s.plan a.degree := a.scale
  have size : 400000000 ≤ j.s.plan.R := by
    rw [scale.rate]
    have big : 258 ≤ j.s.plan.a := by have := scale.boxes; have := scale.spare;omega
    exact (by decide : 400000000 ≤ 210*258^5).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _))
  have sum := Stage.patch_size (s:=j.s) size
  have right := (scheduled l a.scale v).2.trans_le
    (Live.Caller.Last.ordered (show l.val+1 ≤ h.val from lt))
  have raw : j.s.Q ≤ Systematic.ReadBack.afterRead ⟨j.s,0,305⟩ := by
    unfold Systematic.ReadBack.afterRead Systematic.ReadBack.fetching
    dsimp only
    omega
  unfold firing at *
  omega

variable (strip : j.RimStrip o u b m) (time : u+j.s.high ≤ b)
include strip time

theorem elapsed {y z p : Time} (v : valid j.s i bit) (lt : l < h)
    (lo : u ≤ d) (hi : r ≤ b)
    (early : Copy a j (Nineteen.place j.s o i) i d r p y bit l) (seq : y ≤ q)
    (late : Copy a j (Nineteen.place j.s o i) i d r q z bit h) :
    y + 2095715 * j.s.high < q := by
  let x := Nineteen.place j.s o i
  have first := lo.trans (early.edge.below.le.trans early.edge.call.before.le)
  have last := late.edge.call.before.le.trans (late.edge.bound.trans hi)
  have c := Ballot.column strip v.1 time
  have run : MemberRun j.A x y q :=
    ⟨j.ground,seq,fun t b => c.live _ ⟨first.trans b.1,b.2.trans last⟩,
      fun t b => c.tests _ ⟨first.trans b.1,b.2.trans last⟩⟩
  by_contra! short
  have g := j.body_drift run (n:=2095715) (by simpa using short)
    (fun t b => Ballot.notCut strip v.1 time _ ⟨first.trans b.1,b.2.trans last⟩)
  change ageAt j (Nineteen.place j.s o i) q ≤ ageAt j (Nineteen.place j.s o i) y + 2*2095715+2 at g
  rw [late.edge.old,early.edge.new] at g
  have := gap a j v lt
  omega

end
end Gacs.Paper.Frontier.Caller

