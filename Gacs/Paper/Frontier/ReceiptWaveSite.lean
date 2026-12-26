module

public import Gacs.Paper.Frontier.ReceiptWaveCause

/-! §18.1. The oriented address, old call, enabled posting guard and representability of the new stamp are all supplied by the installed member column. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail
variable {loc : ℕ → ℤ} {i n : ℕ} {seed : Time}

variable (line : File a j loc k lo hi) (on : i < j.s.Q)
    (low : lo ≤ u) (high : t ≤ hi) (read : PhysicalRead j.A (loc i) u t)
include line on low high read

theorem postSite :
    let q := sight a j (loc i) u
    q.center.here.member = true ∧
    q.center.here.addr = Live.Mail.place j.s k i ∧
    q.center.here.age = ageAt j (loc i) u ∧
    (Store.header j.s).optional.ok (some (Live.issued q.center.here f)) := by
  let col := line.members i on
  have age : u ∈ Set.Icc lo hi := ⟨low,read.before.le.trans high⟩
  have alive := col.run.live _ ⟨low.trans read.before.le,high⟩
  have current : (j.cell (j.h (loc i) u)).2.core.val.kind = .member := col.run.live _ age
  have info := (oldRack a j read alive).2
  have locEq : (sight a j (loc i) u).center.here.addr = Live.Mail.place j.s k i := by
    rw [info]; exact col.place _ age
  have time : (sight a j (loc i) u).center.here.age = ageAt j (loc i) u := by rw [info];rfl
  refine ⟨?_,locEq,time,?_⟩
  · rw [info];exact decide_eq_true current
  have z := Live.Mail.onto j.s k (i:=(i:ℤ)) (by unfold Live.Mail.within;omega)
  have b : (sight a j (loc i) u).center.here.addr.toNat < j.s.U := by
    rw [locEq]
    unfold Live.Mail.within at z
    unfold Level.U;omega
  exact Store.valid_stamp _ _ b b (time.trans_lt (j.A.F (j.h (loc i) u)).age.isLt)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
