module

public import Gacs.Paper.S17.RearLine

/-! 17.2 → Frontier.Window.backing and exposure. Track actual member lifetimes over each reserve, independently of the scheduled grant order. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

/-- Common physical facts for a retained attempt. No backing, exposure,
Purge outcomes, death-bit values or time of the next grant are prescribed. -/
structure TurnDuty (f : Gap15.Fields A) (portal : Portal s A.M) (o : ℤ) (rim : Rims s)
    (a d t : Time) where
  start : OldRow A o rim a
  checks : RepairInterval A (rimSpace A o) a t
  act : Protocol f
  delay : ℕ
  clock : ClearClock f delay
  cost : t < a+(delay:Time)*A.M.P.lower
  life : LifeRules A act.kill
  steady : Retained A o a d
  before : d ≤ t
  enough : rounds A a rim.length ≤ d
  age : ∀ x ∈ rimSpace A o, ∀ u ∈ Set.Icc a t, member A x u → (A.F (A.h x u)).age.val ≠ s.U-1
  actor : ∀ z, (portal.repair z).toActor = A.F z

namespace TurnDuty
variable {portal : Portal s A.M} (k : TurnDuty f portal o rim a d t)
    (turn : i < rim.length) (ready : workingAt A o rim a i) (gap : missingAt A o rim a i)
include k turn ready

/-- A current donor is present at every date in its assigned turn. -/
theorem member_life :
    MemberRun A (rim.point A o i) (rounds A a i) (rounds A a (i+1)) :=
  k.checks.current k.steady k.before turn ready ((earlier A a turn).trans k.enough)

include gap
/-- The next position is missing. Hence the physical edge cannot be paired
even through an unseen neighbor or a false cut at the last age. -/
theorem unpaired (l : rounds A a i ≤ b) (e : b ≤ rounds A a (i+1)) :
    ¬paired (repairCells (localView portal A.h (rim.point A o i) b)) rim.rightward :=
  fun g => k.checks.open_face k.steady k.before turn ready ((earlier A a turn).trans k.enough)
    k.act gap k.age l e (portal_pair k.actor g)

/-- The living donor has a path back to its own shoulder. A putative
forward origin would force a member in the very opening being served. -/
theorem rooted_back (l : rounds A a i ≤ b) (e : b ≤ rounds A a (i+1)) :
    RimRoot A (rimSpace A o) a b (!rim.rightward) (rim.point A o i) := by
  have site : rim.point A o i ∈ rimSpace A o := ⟨_,rim.on_grid turn,rfl⟩
  have alive := (k.member_life turn ready).live b ⟨l,e⟩
  have T := ((earlier A a turn).trans k.enough).trans k.before
  obtain ⟨j,z⟩ := k.checks.one_root k.act k.clock k.cost k.life site
    (le_self_add.trans l) (e.trans T) alive
  by_cases eq : j = !rim.rightward
  · rwa [←eq]
  have dir : j = rim.rightward := by
    cases j <;> cases y : rim.rightward <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false,Bool.false_eq_true,Bool.true_eq_false]
  subst j
  cases z with
  | old _ initial _ => exact .old site initial alive
  | link _ _ _ _ next₀ =>
    rw [rim.aimed A o turn] at next₀
    exact (gap _ l e next₀.on.2).elim

/-- Every bond in the donor's required rear line is a physical link
between members at this exact time. -/
theorem behind (l : rounds A a i ≤ b) (e : b ≤ rounds A a (i+1))
    {n : ℕ} (short : n < delta) :
    let y := baseAt A o (rim.behind i n)
    let w := baseAt A o (rim.behind i (n+1))
    member A y b ∧ member A w b ∧ near A y (!rim.rightward) = w ∧
      Gap15.neighborsAt A y (!rim.rightward) b :=
  k.start.lineage k.checks turn (le_self_add.trans l)
    (e.trans (((earlier A a turn).trans k.enough).trans k.before))
    (k.rooted_back turn ready gap l e) short

/-- The last member of the watched line is tested, and unless it is the colony end
it is itself physically linked to a further member behind it. -/
theorem last (l : rounds A a i ≤ b) (e : b ≤ rounds A a (i+1)) :
    guard A.M A.h (baseAt A o (rim.behind i delta)) b true ∧
    ((rim.behind i delta:ℤ) ≠ endAddr s (!rim.rightward) →
      let y := baseAt A o (rim.behind i delta)
      let w := baseAt A o (rim.behind i (delta+1))
      member A y b ∧ member A w b ∧ near A y (!rim.rightward) = w ∧
        Gap15.neighborsAt A y (!rim.rightward) b) := by
  have T := ((earlier A a turn).trans k.enough).trans k.before
  refine ⟨(k.checks.tests _ ⟨_,rim.enough turn le_rfl,rfl⟩).check (Or.inl rfl)
    (le_self_add.trans l) (e.trans T),fun inner => ?_⟩
  obtain ⟨fits,deep⟩ := rim.beyond turn inner
  exact k.start.lineage_gen k.checks turn (le_self_add.trans l) (e.trans T)
    (k.rooted_back turn ready gap l e) fits deep

end TurnDuty

end
end Gacs.Paper.Seventeen
