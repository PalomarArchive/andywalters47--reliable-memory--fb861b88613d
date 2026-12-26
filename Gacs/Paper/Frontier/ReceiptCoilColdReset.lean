module

public import Gacs.Paper.Frontier.ReceiptCoilColdStamp

/-! §16.4. A thawed continuing member that actually goes below its prior age has crossed its own Finish. Charge all the next observations against that reset. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

variable {start z m v d₀ d₁ s₀ : Time} {h dst src : ℤ} {sn dn sp dp : ℕ}
local notation "H" => j.s.high
local notation "D" => (r.L:ℤ)
local notation "due" => reportsBy j.s start
local notation "paidAt" => rolling j.s start
variable {endAt y₀ : Time} {α β : ℕ}
local notation "moment" => heightAt j dst dn
local notation "port" => Post.port j dst dn
local notation "mem" => Post.memory j dst dn
local notation "post" => Post.Read j dst d₀ d₁ dn
local notation "label" => ageAt j (cells h)
local notation "faceK" => (!r.k)
local notation "front" => readyAt q z H
local notation "tracked" => Channel.Covers a j r f z endAt h

theorem noFall {s : Level} {p : Ten.Input (Control.S s)} {z : Control.D s}
    (rule : Control.Follows p z) (old : p.center.2.kind = .member)
    (now : z.kind = .member) (warm : (Control.cells p).center.frozen.val = 0) :
    p.center.2.repair.age.val ≤ z.repair.age.val ∨ z.repair.age.val = 0 := by
  rcases cold_price rule old now warm with ⟨_,⟨eq,_⟩|⟨eq,_⟩⟩|⟨same,_⟩
  · exact .inl (by rw [eq])
  · exact .inr eq
  left
  rw [←same]
  change (Control.cells p).center.age.val ≤
    (march (Control.cells p) p.center.2.marchWait).1.age.val
  obtain ⟨e,k₁,k₂⟩ := Fifteen.march_amount (Control.cells p) p.center.2.marchWait
  omega

theorem byReset {x : ℤ} (run : MemberRun j.A x hi t)
    (free : ∀ v ∈ Set.Icc hi t, (j.A.F (j.h x v)).frozen.val = 0)
    (low : ageAt j x t < ageAt j x hi) :
    ∃ m ∈ Set.Ioc hi t, ageAt j x m = 0 := by
  let P := fun z => ageAt j x hi ≤ (j.A.F z).age.val
  obtain ⟨m,after,done,sw,miss,rem⟩ := firstExit (x:=x) (P:=P)
    j.ground.regular.right j.ground.regular.finite run.first le_rfl low.not_ge
  obtain ⟨u,call⟩ := run.read_switch after done sw
  have inside := max_lt after call.before
  have valid := Set.mem_Icc.mpr ⟨le_max_left hi u,inside.le.trans done⟩
  have same := call.held _ (le_max_right hi u) inside
  have member : (j.A.F (j.A.h x (max hi u))).kind = .member := run.live _ valid
  have thaw : (j.A.F (j.A.h x (max hi u))).frozen.val = 0 := free _ valid
  have ok : ageAt j x hi ≤ (j.A.F (j.A.h x (max hi u))).age.val :=
    rem _ valid.1 inside
  rw [same] at member thaw ok
  have step := noFall (j.physical (atTime j.h u) x _ call.called) member
    (run.live m ⟨after.le,done⟩) thaw
  exact ⟨m,⟨after,done⟩,step.resolve_left fun h => miss (ok.trans h)⟩

theorem afterReset {x : ℤ} (run : MemberRun j.A x hi t)
    (free : ∀ v ∈ Set.Icc hi t, (j.A.F (j.h x v)).frozen.val = 0)
    (early : start ≤ hi) (limit : t ≤ start+spanCost j.s) (size : 1024 ≤ j.s.plan.K)
    (late : j.s.process < ageAt j x hi + Live.margin j.s) :
    Channel.outside j.s (ageAt j x t) := by
  rcases le_or_gt (ageAt j x hi) (ageAt j x t) with old|new
  · exact .inr (late.trans_le (Nat.add_le_add_right old _))
  obtain ⟨m,⟨after,paid⟩,reset⟩ := byReset run free new
  have sub := run.during after.le paid le_rfl
  have cost := Reserve.paid (j:=j) (n:=20*Live.margin j.s) sub
    (fun v h => free v ⟨after.le.trans h.1,h.2⟩)
    (limit.trans (add_le_add_left (early.trans after.le) _))
  have huge : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ size
  have := (stages j.s).1
  exact .inl (by omega)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

