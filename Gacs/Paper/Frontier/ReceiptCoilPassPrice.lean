module

public import Gacs.Paper.Frontier.ReceiptCoilPassRenew

/-! §16.4. The same donor strip yields a bound in donor ages on the physical time elapsed since the cached sender observation. -/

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

theorem donorPrice (path : Channel.Route a j r f lo hi)
    (left : D ≤ h) (right : h < q) (body : j.BodyStrip src s₀ hi sp)
    (warm : EarlyStrip.margin j s₀ ≤ lo) (on : sn < j.s.Q)
    (loc : cells h = Nineteen.place j.s src sn)
    (early : lo ≤ start) (lived : start ≤ hi) (short : hi ≤ due) :
    label hi ≤ label start + 440*j.s.Q := by
  have run : MemberRun j.A (cells h) start hi := by
    have covered : sites h := ⟨left,by omega⟩
    exact ⟨j.ground,lived,
      fun _ date => (path.member _ covered _ ⟨early.trans date.1,date.2⟩).mpr (.inl right),
      fun _ date => path.tests _ covered _ ⟨early.trans date.1,date.2⟩⟩
  have free : ∀ v ∈ Set.Icc start hi, (j.A.F (j.A.h (cells h) v)).frozen.val = 0 := by
    intro v valid
    have pos : 0 < H := j.M.P.pos.trans_le j.M.P.ordered
    have late : s₀+2817*H < v := by
      refine lt_of_lt_of_le ?_ (warm.trans (early.trans valid.1))
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (2817:Time)<2820) pos) _
    rw [loc]
    exact j.cold_all body.dry body.safe body.rows late valid.2
      (j.row_resident (body.rows v ⟨le_self_add.trans late.le,valid.2⟩) on)
  have paid := Reserve.paid (j:=j) (n:=38500*j.s.Q) run free
    (by push_cast;exact short)
  have := (stages j.s).1
  omega

theorem donorBound (path : Channel.Route a j r f lo hi)
    (left : D ≤ h) (right : h < q) (body : j.BodyStrip src s₀ hi sp)
    (warm : EarlyStrip.margin j s₀ ≤ lo) (on : sn < j.s.Q)
    (loc : cells h = Nineteen.place j.s src sn)
    (early : lo ≤ start) (time : m ∈ Set.Icc start hi)
    (safe : Live.safe j.s (some (label m)) = true) :
    Live.margin j.s < label hi ∧ label start+Live.margin j.s ≤ j.s.process ∧
    (hi = due → label hi + Live.margin j.s ≤ j.s.process + 440*j.s.Q) := by
  have before : label start ≤ label m := by
    rw [loc]; exact body.monotone on (warm.trans early) time.1 time.2
  have after : label m ≤ label hi := by
    rw [loc]; exact body.monotone on (warm.trans (early.trans time.1)) time.2 le_rfl
  simp only [Live.safe, decide_eq_true_eq] at safe
  refine ⟨safe.1.trans_le after,by omega,fun eq => ?_⟩
  have charge := donorPrice path left right body warm on loc early (time.1.trans time.2) eq.le
  omega

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
