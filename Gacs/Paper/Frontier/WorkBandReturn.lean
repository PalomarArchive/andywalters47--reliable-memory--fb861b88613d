module

public import Gacs.Paper.Frontier.WorkBandFacing

/-! §19.6. The same readback argument works for command digits,
their joined suffix and the resulting broadcast. A consumer can
charge an arbitrary margin of up to four colony widths to earlier
stages, while accounting for each site's own age at the read. -/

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


namespace Orders
open Caller
open Ballots (beginAge endAge spanSize)

variable {α : Type} {read : j.L.S → α} {write : Time → α}
  (b : Stretch j o lo hi pivot) (on : i < j.s.Q)

def Wire (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (r : Fin 3)
    (read : j.L.S → α) (write : Time → α) :=
  ∀ ⦃u t : Time⦄, u ∈ Set.Icc lo hi → t ∈ Set.Icc lo hi →
    Gap15.producedAt j.A (point j o i) u t →
    read (j.h (point j o i) t) =
      if beginAge j.s r ≤ heightAt j o i u ∧ heightAt j o i u < endAge j.s r
      then write u else read (j.h (point j o i) u)

theorem margin (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) :
    beginAge s r + 4*s.Q+2 < endAge s r := by
  have := (interval s r room).2.2.2
  have := (stages s).1
  have : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  unfold beginAge endAge; omega

variable (law : Wire j o lo hi i r read write)
include b on law

theorem stopped (range : w ∈ Set.Icc lo hi) (last : endAge j.s r ≤ heightAt j o i w) :
    ∃ u ∈ Set.Icc lo hi, heightAt j o i u + 1 = endAge j.s r ∧
      read (j.h (point j o i) w) = write u := by
  let x := point j o i
  let phase := endAge j.s r - 1
  have first := spanSize j.s r b.room
  have early : heightAt j o i lo < phase := by
    have h := compute j.s b.room
    have q := b.small on
    unfold phase;omega
  have whole := b.run on
  have life : MemberRun j.A x lo w := ⟨j.ground,range.1,
    fun t e => whole.live _ ⟨e.1,e.2.trans range.2⟩,
    fun t e => whole.tests _ ⟨e.1,e.2.trans range.2⟩⟩
  have safe := fun t (h : t ∈ Set.Icc lo w) =>
    Ballot.notCut b.strip on b.time t ⟨h.1,h.2.trans range.2⟩
  have top : phase < heightAt j o i w := by unfold phase;omega
  obtain ⟨d,e,start,bound,step,day,_,value,_⟩ := Ballot.sourceAt life safe phase 0
    read write
    (by
      intro f h n₀ changed
      obtain ⟨d,act,old⟩ := PairGrid.active (A:=j.A) f life n₀ changed
      refine ⟨d,act,old,?_⟩
      intro lower
      change phase ≤ heightAt j o i d at lower
      have before := (f.point n₀).2.1
      have late : lo ≤ d := by
        by_contra! e
        have same : j.h x lo = j.h x d := act.held _ e.le
          ((f.point n₀.le).1.trans_lt (f.strict _ _ (Nat.lt_succ_self _) n₀))
        apply early.not_ge
        change phase ≤ Ballot.ageAt j x lo
        unfold Ballot.ageAt
        rw [same]
        exact lower
      have dw := act.before.le.trans before
      have last := dw.trans range.2
      have p := law ⟨late,last⟩
        ⟨(f.point n₀).1,before.trans range.2⟩ act.called
      change read (j.h (point j o i) (f.date (h+1))) = if heightAt j o i d = phase then _ else read (j.h (point j o i) d)
      have iff : (beginAge j.s r ≤ heightAt j o i d ∧ heightAt j o i d < endAge j.s r) ↔
          heightAt j o i d = phase := by unfold phase at lower ⊢;omega
      simpa only [iff] using p) early top
  change heightAt j o i d = phase at day
  exact ⟨d,⟨start.le,step.before.le.trans (bound.trans range.2)⟩,by unfold phase at day;omega,
    value.symm⟩

theorem source (limit : k ≤ 4*j.s.Q) (date : t ∈ Set.Icc lo hi)
    (high : beginAge j.s r + k < heightAt j o i t) :
    ∃ u ∈ Set.Icc lo hi,
      beginAge j.s r + k ≤ heightAt j o i u ∧
      heightAt j o i u < endAge j.s r ∧ read (j.h (point j o i) t) = write u := by
  have budget := spanSize j.s r b.room
  rcases lt_or_ge (heightAt j o i t) (endAge j.s r) with young|late
  · obtain ⟨u,start,order,call,age⟩ := b.previous on date.1 date.2 (by omega)
    have last := order.trans date.2
    have warm := b.heated on start last (by omega)
    have bound : heightAt j o i u ≤ heightAt j o i t :=
      b.strip.monotone on warm.le order date.2
    refine ⟨u,⟨start,last⟩,by omega,by omega,?_⟩
    rw [law ⟨start,last⟩ date call,ite_eq_left (by omega)]
  obtain ⟨u,inside,age,bit⟩ := stopped b on law date late
  have enough := margin j.s r b.room
  exact ⟨u,inside,by omega,by omega,bit⟩

end Orders
end
end Gacs.Paper.Frontier.WorkBand
