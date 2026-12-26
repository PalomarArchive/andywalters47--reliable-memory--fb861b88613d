module

public import Gacs.Paper.Frontier.WorkBandRise

/-! §§16.4,19.5. Each of the three scalar passes has its own actual
reset age. The following short block of the charged computation has
exactly one idle age, then the March command throughout. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

def resetAge (s : Level) (r : Fin 3) := Wave.origin s r + 2*Eval.unit s

theorem interval (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) :
    s.compute ≤ resetAge s r ∧ resetAge s r + 18*s.Q < Wave.origin s r+Eval.span s ∧
    resetAge s r + 18*s.Q < s.process ∧ 18*s.Q < Eval.unit s := by
  have h := compute s room
  have h' := (Wave.room s r).1
  have l : s.compute ≤ Wave.origin s r := Nat.le_add_right _ _
  have size := (stages s).1
  unfold resetAge Eval.unit
  unfold Eval.span at *
  omega

theorem clock_at (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R)
    {k : ℕ} (lo : resetAge s r ≤ k) (hi : k ≤ resetAge s r + 18*s.Q) :
    ((Live.clock s k).reset = true ↔ k = resetAge s r) ∧
    ((Live.clock s k).march = true ↔ resetAge s r + 1 < k) := by
  have h := interval s r room
  have a := h.1.trans lo
  have b := hi.trans_lt h.2.2.1
  have lower : Wave.origin s r ≤ k := le_self_add.trans lo
  have small : k - Wave.origin s r < Eval.span s := by omega
  have eq : (k - s.compute) % Eval.span s = k - Wave.origin s r := by
    have q : k - s.compute = k - Wave.origin s r + Eval.span s*r.val := by
      rw [Nat.mul_comm]; unfold Wave.origin at lower ⊢; omega
    rw [q,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  have tick : (Live.clock s k).tick = k - Wave.origin s r := eq
  have unit : (Live.clock s k).unit = Eval.unit s := rfl
  have on : (Live.clock s k).computing = true := decide_eq_true ⟨a,b⟩
  rw [Live.Clock.reset,Live.Clock.march,Bool.and_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  simp only [on,tick,unit,true_and]
  unfold resetAge at lo hi ⊢
  have := h.2.2.2
  omega

/-- An undamaged part of one evaluation. Its initial row might
itself be deep in Compute. The only timing fact needed for local
publication is an adequate thaw margin before the next reset. -/
structure Passage (j : Stage D δ) (o : ℤ) (lo hi : Time) (pivot : ℕ) (r : Fin 3) : Prop where
  strip : j.RimStrip o lo hi pivot
  room : 400000000 ≤ j.s.plan.R
  time : lo+j.s.high ≤ hi
  small : ∀ {i}, i < j.s.Q → heightAt j o i lo + 7000 < resetAge j.s r

theorem Stretch.passage (b : Stretch j o lo hi pivot) (r : Fin 3) : Passage j o lo hi pivot r :=
  ⟨b.strip,b.room,b.time,fun {i} on => by
    have a := b.small on
    have h := (interval j.s r b.room).1
    have c := compute j.s b.room
    have size := (stages j.s).1
    omega⟩

namespace Passage
variable (b : Passage j o lo hi pivot r)
include b

theorem run (on : i < j.s.Q) : MemberRun j.A (point j o i) lo hi :=
  Ballot.column b.strip on b.time

theorem drift (on : i < j.s.Q) (start : lo ≤ u) (order : u ≤ t) (stop : t ≤ hi)
    (duration : t ≤ u+(k:Time)*j.s.high) :
    heightAt j o i t ≤ heightAt j o i u + 2*k+2 := by
  have g := b.run on
  have run : MemberRun j.A (point j o i) u t :=
    ⟨j.ground,order,fun v d => g.live v ⟨start.trans d.1,d.2.trans stop⟩,
      fun v d => g.tests v ⟨start.trans d.1,d.2.trans stop⟩⟩
  exact j.body_drift run duration
    (fun v d => Ballot.notCut b.strip on b.time v ⟨start.trans d.1,d.2.trans stop⟩)

theorem heated (on : i < j.s.Q) (start : lo ≤ u) (stop : u ≤ hi)
    (phase : resetAge j.s r ≤ heightAt j o i u) : EarlyStrip.margin j lo < u := by
  by_contra! bad
  have cap := b.drift (k:=2820) on le_rfl start stop (by
    rw [Nat.cast_ofNat]; exact bad)
  have a := b.small on
  omega

end Passage

structure Pass (j : Stage D δ) (o : ℤ) (lo hi : Time) (pivot : ℕ) (r : Fin 3)
    (context : Prop := Stretch j o lo hi pivot) where
  span : context
  passage : Passage j o lo hi pivot r
  boot : ℕ → ℕ
  stop : ℕ
  launch : ∀ i < j.s.Q, Rise j o lo hi i (resetAge j.s r) (boot i)
  done : Rise j o lo hi 0 (resetAge j.s r + 16*j.s.Q) stop
  cut : ℕ
  extendTo : stop ≤ cut
  endDate : (cut:Time) ≤ hi
  maxAge : heightAt j o 0 cut ≤ Wave.origin j.s r + Eval.span j.s + j.s.Q

def Stretch.period (b : Stretch j o lo hi pivot) (r : Fin 3) :
    Pass j o lo hi pivot r := by
  have h := interval j.s r b.room
  have first := fun i (on : i < j.s.Q) => b.locate on h.1 (le_self_add.trans h.2.2.1.le)
  let boot := fun i => if e : i < j.s.Q then (first i e).choose else 0
  have later := b.locate (i:=0) (k:=resetAge j.s r + 16*j.s.Q) (by have := (stages j.s).1;omega)
    (h.1.trans le_self_add) (by omega)
  exact ⟨b,b.passage r,boot,later.choose,fun i on => by
    dsimp only [boot]
    rw [dite_eq_left on]
    exact (first i on).choose_spec,later.choose_spec,later.choose,le_rfl,
    later.choose_spec.ends,by
      rw [later.choose_spec.post]
      have := (stages j.s).1
      omega⟩

end
end Gacs.Paper.Frontier.WorkBand
