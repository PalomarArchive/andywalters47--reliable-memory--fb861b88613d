module

public import Gacs.Paper.Frontier.WorkBandHistory
public import Gacs.Paper.Frontier.WorkBandPlaces

/-! §19.5. Trace a watched lane back to the actual physical read that carried this pitch across the chosen age. Earlier retries at the same age and simultaneous changes at other pitches are permitted. -/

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

variable {α : Type} (b : Passage j o lo hi pivot r) (on : i < j.s.Q)
include b on
theorem trace (fee : launchRoom j o lo r) (range : w ∈ Set.Icc lo hi) (phase : ℕ)
    (first : threshold j.s r ≤ phase) (enough : phase < heightAt j o i w)
    (read : j.L.S → α) (input : Time → α)
    (rule : ∀ ⦃u t : Time⦄, lo < u → t ≤ hi →
      PhysicalRead j.A (point j o i) u t →
      phase ≤ heightAt j o i u → heightAt j o i u ≤ heightAt j o i w →
      read (j.h (point j o i) t) =
        if heightAt j o i u = phase then input u else read (j.h (point j o i) u)) :
    ∃ u t, lo < u ∧ t ≤ w ∧ PhysicalRead j.A (point j o i) u t ∧
      heightAt j o i u = phase ∧ heightAt j o i t = phase+1 ∧
      read (j.h (point j o i) w) = input u ∧
      read (j.h (point j o i) w) = read (j.h (point j o i) t) := by
  let x := point j o i
  have early : heightAt j o i lo < phase := by
    have q := fee i on
    omega
  have whole := b.run on
  have life : MemberRun j.A x lo w := ⟨j.ground,range.1,
    fun t e => whole.live _ ⟨e.1,e.2.trans range.2⟩,
    fun t e => whole.tests _ ⟨e.1,e.2.trans range.2⟩⟩
  have safe := fun t (h : t ∈ Set.Icc lo w) =>
    Ballot.notCut b.strip on b.time t ⟨h.1,h.2.trans range.2⟩
  obtain ⟨u,t,lu,tw,op,before,after,hit,kept⟩ := Ballot.sourceAt life safe phase 0 read input
    (by
      intro f h l changed
      obtain ⟨d,act,old⟩ := PairGrid.active (A:=j.A) f life l changed
      refine ⟨d,act,old,?_⟩
      intro lower
      change phase ≤ heightAt j o i d at lower
      have before := (f.point l).2.1
      have late : lo < d := by
        by_contra! e
        have same : j.h x lo = j.h x d := act.held _ e
          ((f.point l.le).1.trans_lt (f.strict _ _ (Nat.lt_succ_self _) l))
        apply early.not_ge
        change phase ≤ Ballot.ageAt j x lo
        unfold Ballot.ageAt
        rw [same]
        exact lower
      have dw := act.before.le.trans before
      have last := dw.trans range.2
      have warm := b.thawed fee on late.le last ((first.trans lower).trans le_self_add)
      exact rule late (before.trans range.2) act lower
        (b.strip.monotone on warm.le dw range.2)) early enough
  exact ⟨u,t,lu,tw,op,before,after,hit.symm,kept.symm⟩

end Loading

end
end Gacs.Paper.Frontier.WorkBand
