module

public import Phase22.Root
public import Gacs.Paper.S17.FamilyTime

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

/-- A large phase witnessed at some descendant of root q in this window. -/
def Hot (j : MachineStage g) (o y : ℤ) (a b : Time) (D q : ℕ) :=
  ∃ i t, t ≤ b ∧ Line j o y a i t q ∧
    D+2000000000000+q*3000000000000 < depth j y i t

/-- The elimination hypothesis is silent about every cold root. -/
def Gone (j : MachineStage g) (o y : ℤ) (a b u : Time) (D q : ℕ) :=
  ∀ k < q, Hot j o y a b D k → ∀ i t, u ≤ t → t ≤ b → ¬Line j o y a i t k

variable (w : RimTests j.A o y true a b) (span : b ≤ a+10000000000*j.s.high)
include w span

theorem lower (hot : Hot j o y a b D q) (cap : q ≤ 43)
    (here : Line j o y a i t q) (done : t ≤ b) :
    D+q*3000000000000 < depth j y i t := by
  obtain ⟨k,v,stop,other,large⟩ := hot
  have := spread w span cap other stop here done
  omega

/-- With adjacent members an earlier outward root would itself be hot. -/
theorem least (clear : Gone j o y a b u D q) (hot : Hot j o y a b D q)
    (limit : q ≤ 43) (warm : beginRim j.s a ≤ u) (now : t ∈ Set.Icc u b)
    (here : Line j o y a (i+1) t q) :
    anyExposed (rimRead j.fields (ray j.s y true) (i+1) t) ∨
      (Line j o y a i t q ∧ Fourteen.higher (rimRead j.fields (ray j.s y true) (i+1) t)) := by
  have d := j.protocol (Sprout.funds j)
  have at₀ := here.current.2
  have cap : q ≤ 75 := by omega
  have h := here.distance.1.trans cap
  have start := warm.trans now.1
  have eligible := (w.geometry.inner (by omega) at₀).2 (Nat.succ_pos i)
  rcases pressure_or_bond j.fields at₀ eligible with e|⟨bond,read⟩
  · exact Or.inl e
  rw [w.aheadAt] at bond read
  have act := w.outer d.table h start now.2 at₀ bond
  obtain ⟨m,same⟩ := w.classify d j.clearClock j.orders (by omega)
    ((geared j.s a).trans_le start) now.2 act
  have no : ¬m < q := by
    intro lt
    have fee : depth j y (i+1) t ≤ depth j y i t + 1 := backwards (sibling_offset bond)
    have high := lower w span hot limit here now.2
    have other : Hot j o y a b D m := ⟨i,t,now.2,same,by omega⟩
    exact clear m lt other i t now.1 now.2 same
  obtain ⟨eq,high⟩ := (stacked d (w.nonrise j.clearClock) here same cap now.2).resolve_left no
  subst m
  refine Or.inr ⟨same,!true,fun q => eligible (by
    have h := q.2
    rwa [show ((rimRead j.fields (ray j.s y true) (i+1) t).center).toHead =
      (atCell j.A ⟨(ray j.s y true).place (i+1),t⟩).toHead from
      congrArg (fun z => z.toCell.toHead) (j.fields.actor _)] at h),?_⟩
  unfold rimRead
  rw [read]
  exact high

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
