module

public import Gacs.Paper.Frontier.WorkBandGate

/-! §§16.4,19.5. Stop the observation when pitch zero first passes a
fixed age inside Interpret. Every pitch has already reset and had at
least Q full upper dwells with March turned on. Earlier active reads
can only see neighbours that have completed their own reset. -/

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

namespace Pass
variable {context : Prop} (g : Pass j o lo hi pivot r context)
include g

theorem started : lo ≤ g.stop :=
  le_self_add.trans g.done.warm.le

theorem heldAt (on : i < j.s.Q) (lower : (g.boot i:Time) ≤ u)
    (endAt : u ≤ g.stop) : resetAge j.s r < heightAt j o i u := by
  have l := g.launch i on
  exact (Nat.lt_succ_self _).trans_le (l.post.ge.trans
    (g.passage.strip.monotone on l.warm.le lower (endAt.trans g.done.ends)))

theorem loaded (on : i < j.s.Q) (low : lo ≤ u) (endAt : u ≤ hi)
    (h : resetAge j.s r < heightAt j o i u) : (g.boot i:Time) ≤ u := by
  by_contra! bad
  obtain ⟨a,warm,call,age⟩ := (g.launch i on).pre
  rcases le_total u a with e|e
  · have m := g.passage.heated on low endAt h.le
    exact h.not_ge ((g.passage.strip.monotone on m.le e
      (call.before.le.trans (g.launch i on).ends)).trans age.le)
  have eq : j.h (point j o i) u = j.h (point j o i) a := call.held _ e bad
  unfold heightAt Ballot.ageAt at h age
  rw [eq,age] at h
  omega

theorem range (on : i < j.s.Q) :
    resetAge j.s r + 15*j.s.Q ≤ heightAt j o i g.stop ∧
    heightAt j o i g.stop ≤ resetAge j.s r + 18*j.s.Q := by
  have p := (g.passage.strip.rows g.stop ⟨g.started,g.done.ends⟩).2.1
  have zero : 0 < j.s.Q := Nat.zero_lt_of_lt on
  have a := pitch_distance (s:=j.s) (n:=j.s.Q) p on 0 zero (by omega) (by omega)
  have b := pitch_distance (s:=j.s) (n:=j.s.Q) p zero i on (by omega) (by omega)
  have h : (stateRow j.r j.h o g.stop 0).age.val = resetAge j.s r + 16*j.s.Q + 1 :=
    g.done.post
  change _ ≤ (stateRow j.r j.h o g.stop i).age.val ∧
    (stateRow j.r j.h o g.stop i).age.val ≤ _
  omega

theorem ordered (on : i < j.s.Q) : g.boot i ≤ g.stop := by
  have young := (g.range on).1
  exact Nat.cast_le.mp (g.loaded on g.started g.done.ends (by omega))

theorem overlap (on : i < j.s.Q) (early : lo ≤ u)
    (low : (g.stop:Time) ≤ u+(j.s.Q:Time)*j.s.high) (endAt : u ≤ g.stop) :
    resetAge j.s r + 1 < heightAt j o i u := by
  have h := g.passage.drift on early endAt g.done.ends low
  have b := (g.range on).1
  have size := (stages j.s).1
  omega

theorem enough : lo+(j.s.Q:Time)*j.s.high < g.stop := by
  by_contra! short
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have b := g.overlap on le_rfl short g.started
  have e := g.passage.small on
  omega

theorem control (on : i < j.s.Q) (fromBoot : (g.boot i:Time) ≤ u)
    (endAt : u ≤ g.stop) :
    let c := command D.toTower j.n (j.h (point j o i) u)
    c.reset = false ∧ (c.march = true ↔ resetAge j.s r + 1 < heightAt j o i u) := by
  have high : heightAt j o i u ≤ resetAge j.s r + 18*j.s.Q :=
    (g.passage.strip.monotone on ((g.launch i on).warm.le.trans fromBoot) endAt g.done.ends).trans
      (g.range on).2
  have low := g.heldAt on fromBoot endAt
  have k := clock_at j.s r g.passage.room low.le high
  exact ⟨Bool.eq_false_iff.mpr (mt k.1.mp low.ne'),k.2⟩

theorem neighbor (on : i < j.s.Q) (inside : k < j.s.Q) (left : i ≤ k+1) (right : k ≤ i+1)
    (start : lo ≤ u) (endAt : u ≤ hi)
    (active : resetAge j.s r + 1 < heightAt j o i u) : (g.boot k:Time) ≤ u := by
  have d : heightAt j o i u ≤ heightAt j o k u + 1 :=
    pitch_distance (s:=j.s) (n:=1) (g.passage.strip.rows u ⟨start,endAt⟩).2.1 inside i on right left
  exact g.loaded inside start endAt (by omega)

end Pass
end
end Gacs.Paper.Frontier.WorkBand
