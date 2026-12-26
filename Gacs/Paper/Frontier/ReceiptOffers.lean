module

public import Gacs.Paper.Frontier.ReceiptHorizon

/-! §19.4. At or after a true aperture and before first Compute, the old receiver is either already closed or a fresh decision is paid. Silence is genuine when no age offer ever arrived. A sustained age signal can be tested at real physical read dates. -/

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
variable {n : ℕ} {d : Bool} {s : Level} {z : Latch} {v : Ten.Input View}

theorem quietStart (late : ∀ d, (z.port d).atAge + Live.quiet s ≤ n) : legalAt s n z :=
  fun _ d => .inl (late d)

theorem readyStart (late : ∀ d, (z.port d).atAge ≤ 2*s.Q) : legalAt s (limit s) z := by
  apply quietStart
  intro d
  have := late d
  unfold Live.quiet limit
  omega

theorem silent (e : (offer s v d).age = none) : permitted s n v.center.head.age (offer s v d) := by
  intro _
  rw [e]
  rfl

def supported (j : Stage D δ) (o : ℤ) (lo hi : Time) (i n : ℕ) :=
  ∀ ⦃w u t⦄, Read j o lo hi i w u t → n < heightAt j o i u + Live.quiet j.s →
    heightAt j o i u ≤ n → ∀ d z, (offer j.s (port j o i u) d).age = some z →
      Live.margin j.s < z ∧ z + Live.margin j.s ≤ j.s.process

end Post
open Caller.Field
namespace Post

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
section
variable (b : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)

variable {n : ℕ}
include b on

theorem noOvershoot (start : lo ≤ w) (endAt : t ≤ hi) (before : w ≤ t)
    (cap : heightAt j o i t ≤ n) (threshold : Live.margin j.s+4*j.s.Q+11284 ≤ 2*n) :
    heightAt j o i w ≤ n := by
  rcases le_total w (EarlyStrip.margin j lo) with e|e
  · have cap' := b.drift (k:=2820) on le_rfl start (before.trans endAt) (by
      rw [Nat.cast_ofNat]; exact e)
    have m := b.modest on
    change _ ≤ Live.margin j.s+_ at m
    omega
  exact (b.strip.monotone on e before endAt).trans cap

end

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

variable {n : ℕ}
include b on

theorem eligible (threshold : Live.margin j.s+4*j.s.Q+11284 ≤ 2*n)
    (safe : supported j o lo hi i n) (time : t ≤ hi)
    (age : heightAt j o i t = n) : marks j o lo hi i n t := by
  intro w u r call last d valid
  have upper := noOvershoot a j b on call.start time (call.before.le.trans last) age.le threshold
  have eq : heightAt j o i u = heightAt j o i w :=
    congrArg (fun z => (j.A.F z).age.val) call.held
  cases present : (offer j.s (port j o i u) d).age with
  | none => rfl
  | some z => exact decide_eq_true (safe call valid (eq.trans_le upper) d z present)

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

