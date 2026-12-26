module

public import Gacs.Paper.Time19.DayGuard
public import Gacs.Paper.Time19.FirstAt
public import Gacs.Paper.Time19.Race
public import Gacs.Paper.Time19.Timed
public import Gacs.Paper.Time19.Signal

/-! Center reader for Race.Toss on the nonzero-stage rule.
The age at the start of the stage is positive in Pressure.tossed. Preserve that premise
at the three reads, since poised alone would also include the birth stage.
Adapted from CalledGoal.standing, DominantCall, CenterStep, CenterWrite.trueCoin. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


def standing {p : Design} {δ : ℝ} (j : Stage p δ) (y : ℤ) (k : ℕ) :=
  switch j.h y k ∧ ∀ t ∈ Set.Icc (k:Time) (k+3*j.s.high),
    (j.data y t).kind = .germ

open Control
variable {s : Level} {i : Ten.Input (S s)} {d : D s} {m : ℕ}

/-- The actual germ clock, including shoulder waits, gives the charged
fourth call at the center. The projected rule can write any decision. -/
theorem centralCall (step : Follows i d) (on : d.kind = .germ)
    (ready : poised i.center.2.sprout i.center.2.marchWait m)
    (high : 65 < m) (nonzero : i.center.2.sprout.age.val ≠ 0) :
    poised d.sprout d.marchWait (m-1) ∧ d.sprout.age.val ≠ 0 ∧
      (m = p₁-3 → d.sprout.dominant = i.center.1) := by
  have old : i.center.2.kind = .germ := ready.1.1
  have alive : i.center.2.kind.live := by simp [old,Kind.live]
  have live : d.kind.live := by simp [on,Kind.live]
  have keep : change i = proceed i d.death := by
    rcases (step.survivor alive live).2 with e|⟨_,_,e⟩
    · exact e.2
    have new := step.kind.symm.trans on
    rw [e] at new
    exact (Kind.noConfusion new)
  have prev : ¬ending i := ((step.survivor alive live).2.resolve_right
    (fun q => by have wrong := step.kind.symm.trans on; rw [q.2.2] at wrong; exact Kind.noConfusion wrong)).1
  obtain ⟨r,eq⟩ := step.on live.1
  have a := ready.1.2.1
  have b := ready.1.2.2
  have c := ready.2.1
  have w := ready.2.2
  have stuck : (movement i).1 = (cells i).center ∧ (movement i).2.val = m-1 := by
    have pos : m ≠ 0 := by omega
    have no : m ≠ 1 := by omega
    rw [movement,marchStep]
    simp [waitStep,w,pos,no,show ¬m ≤ Seventeen.pause from not_le_of_gt high]
  have stage : stageUpdate (cells i).center = (cells i).center :=
    ite_eq_right (fun u => c.ne u.2)
  have same : ageOut i = (cells i).center.age := by
    rw [ageOut,ite_eq_right (fun u => Kind.noConfusion (old.symm.trans u.1)),stuck.1]
  have next : d.marchWait = (movement i).2 := by
    rw [eq]
    have fixed : continuing i (change i) := ⟨alive,step.kind ▸ live⟩
    have no : ¬paidCut i := fun q => Kind.noConfusion (old.symm.trans q.2.1)
    unfold put
    split <;> simp only [Control.assembled,ite_eq_left fixed,ite_eq_right prev,march_high i (show 65 < i.center.2.marchWait.val by rw [w]; exact high),ite_eq_right no]
  rw [next,eq,put_sprout,keep]
  refine ⟨⟨⟨old,a,?_⟩,?_,stuck.2⟩,?_,?_⟩
  · change ageOut i = (stageUpdate (cells i).center).stageStart
    rw [same,stage]
    exact b
  · change (ageOut i).val < (stageUpdate (cells i).center).stageEnd.val
    rw [same,stage]
    exact c
  · change (ageOut i).val ≠ 0
    rw [same]
    exact nonzero
  intro h
  change dominantStep i = _
  exact (ite_eq_right (not_not.mpr (show i.center.2.sprout.kind = .germ from old))).trans
    ((ite_eq_left a).trans (ite_eq_left ⟨b,w.trans h,nonzero⟩))

end
end Gacs.Paper.Frontier.Time19.Chase

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t u v w : Time}

def readyAt (j : Stage p δ) (y : ℤ) (u : Time) (m : ℕ) :=
  poised (j.data y u).sprout (j.data y u).marchWait m

theorem activeCenter {m : ℕ} (e : readyAt j y u m) : j.present y u :=
  (p.present _ _).mpr (e.1.1.trans_ne (by decide : Kind.germ ≠ .vac))

variable (a : LocalInput j.trial p.orbit j.n x j.w) (inside : inner p.plan j.n x y)
    {k : ℕ} (first : (k:Time) ≤ byFinish p.plan j.n) (life : standing j y k)
include a inside first life

theorem centerStep {m : ℕ} (high : 65 < m) (stamp : switch j.h y u)
    (e : readyAt j y u m) (low : (k:Time) ≤ u) (stop : u ≤ k + 2*j.s.high)
    (nonzero : (j.data y u).sprout.age.val ≠ 0) :
    ∃ v, Seven.nextSwitch j.h y u v ∧ u+j.s.low ≤ v ∧ v ≤ u+j.s.high ∧
      readyAt j y v (m-1) ∧ (j.data y v).sprout.age.val ≠ 0 ∧ (m = p₁-3 → (j.data y v).sprout.dominant = j.L.L.rand (j.h y u)) := by
  have on := activeCenter e
  have top : u+j.s.high ≤ k+3*j.s.high := by
    refine (add_le_add_left stop _).trans ?_
    exact le_of_eq (by ring)
  have latest := top.trans (add_le_add_left first _)
  have guard := dayGuard a inside (le_self_add.trans latest)
  obtain ⟨v,next,up⟩ := nextAt (j:=j) on guard
  have paid := dayGuard a inside (up.trans latest)
  have bound := Fourteen.lower j.ok.2 stamp next on (own_guard _ paid)
  obtain ⟨q,_,_,_,eq,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next on paid
  change j.h y q = j.h y u at eq
  have old : readyAt j y q m := by
    unfold readyAt Stage.data
    rw [eq]
    exact e
  have here := life.2 v ⟨low.trans next.1.le,up.trans top⟩
  have earlier : (j.data y q).sprout.age.val ≠ 0 := by
    unfold Stage.data
    rw [eq]
    exact nonzero
  obtain ⟨fresh,kept,bit⟩ := centralCall (j.physical _ _ _ act) here old high earlier
  refine ⟨v,next,bound,up,fresh,kept,fun endAt => (bit endAt).trans ?_⟩
  change (j.cell (j.h y q)).1 = _
  rw [eq]
  exact randAt _ _ _ on

end
end Gacs.Paper.Frontier.Time19.Chase

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t u v w : Time}

theorem trueCoin {k : ℕ} (life : standing j y k)
    (pick : coin p j.n j.w y (k + delay p.plan j.n)) :
    readyAt j y k (p₁-1) := by
  obtain ⟨l,eq,see⟩ := pick
  obtain rfl : k = l := Nat.add_right_cancel eq
  have g := life.2 k ⟨le_rfl,le_self_add⟩
  have on := (p.present j.n (j.h y k)).mpr (g.trans_ne (by decide : Kind.germ ≠ .vac))
  have same : watch p.qread j.n j.w y k = j.h y k := presentRead p.qread j.n j.w on
  rw [same] at see
  exact see.1

end
end Gacs.Paper.Frontier.Time19.Chase
