module

public import Gacs.Paper.Frontier.ReceiptSnapshot

/-! §§18.1−19.4. The packed latch and the retrieved scalar update together on an actual installed pre-Compute call. No arithmetic representability of arbitrary incoming ages is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
variable {both : Bool}
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
def snapshot (s : Level) (v : Ten.Input View) :=
  normalize s (hear s .guarded v.center.head.age v.center.old.latch (offer s v))

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
section
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

variable (call : Read j o lo hi i w u t)
include b on

theorem legal (atTime : w ∈ Set.Icc lo hi) :
    (Store.latch j.s).ok (memory j o i w).latch :=
  legalLatch (P:=a.frame) (n:=j.n) _ (((b.strip.rows w atTime).2.2 i on).2)

/-- At the selected time the receiver has passed even the maximum
early drift. Calls pending across that time still see the same age. -/
theorem afterArm {v : Time} (atV : lo ≤ v) (late : v ≤ w)
    (paid : 1024 ≤ j.s.plan.K → 4*j.s.Q+5642 < heightAt j o i v)
    (r : Read j o lo hi i w u t) (large : 1024 ≤ j.s.plan.K) :
    4*j.s.Q < heightAt j o i u := by
  have eq : heightAt j o i u = heightAt j o i w :=
    congrArg (fun z => (j.A.F z).age.val) r.held
  have last := r.before.le.trans r.endAt
  have charge := paid large
  rw [eq]
  rcases le_total v (EarlyStrip.margin j lo) with e|e
  · rcases le_total w (EarlyStrip.margin j lo) with f|f
    · have down := b.sink (k:=2820) on atV late last (by
        rw [Nat.cast_ofNat]; exact f.trans (add_le_add_left atV _))
      omega
    have down := b.sink (k:=2820) on atV e (f.trans last) (by
      rw [Nat.cast_ofNat]; exact add_le_add_left atV _)
    have mono : heightAt j o i (EarlyStrip.margin j lo) ≤ heightAt j o i w :=
      b.strip.monotone on le_rfl f last
    omega
  exact (by omega : 4*j.s.Q < heightAt j o i v).trans_le (b.strip.monotone on e late last)

omit b on in
theorem afterMargin {s : Level} {n : ℕ} (ready : Live.margin s ≤ n)
    (large : 1024 ≤ s.plan.K) : 4*s.Q+5642 < n := by
  have := (Nat.mul_le_mul_right s.Q large).trans ready
  have := (stages s).1
  omega

include call

end

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable (call : Read j o lo hi i w u t)
include b on

include call
end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading


