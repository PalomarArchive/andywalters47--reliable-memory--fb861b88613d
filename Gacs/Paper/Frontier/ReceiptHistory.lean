module

public import Gacs.Paper.Frontier.ReceiptPulse

/-! §19.4. Test coverage at each individual physical observation. Use either the low-row mark or an actual new age followed by compatible receipts. No assumptions on the data bits or on the other side. -/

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

def heardSince (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (d adj : Bool) (t : Time) :=
  ∃ start ∈ Set.Icc lo t,
    (1024 ≤ j.s.plan.K → 4*j.s.Q+5642 < heightAt j o i start) ∧
    ((start = lo ∧ activeAt j.s (heightAt j o i t) d adj (memory j o i lo).latch) ∨
      ∃ w u, Read j o lo hi i w u start ∧ (1024 ≤ j.s.plan.K → 4*j.s.Q < heightAt j o i u) ∧ pulse j.s (heightAt j o i t) d adj (port j o i u)) ∧
    ∀ ⦃w u r⦄, Read j o lo hi i w u r → start ≤ w → r ≤ t →
      compatible j.s (heightAt j o i t) d adj (port j o i u)

def silentSince (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (d : Bool) (t : Time) :=
  absentAt j.s (heightAt j o i t) d (memory j o i lo).latch ∧
    ∀ ⦃w u r⦄, Read j o lo hi i w u r → r ≤ t →
      expired j.s (heightAt j o i t) d (port j o i u)

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

variable {d adj : Bool}
include b on
theorem freshRecord (call : Read j o lo hi i w u t) :
    (port j o i u).center.head.age < j.s.compute ∧
    (Store.latch j.s).ok (port j o i u).center.old.latch := by
  rw [date a j b on call,(stale a j b on call).1]
  exact ⟨call.early,legal a j b on ⟨call.start,call.before.le.trans call.endAt⟩⟩

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

