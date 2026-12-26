module

public import Gacs.Paper.Frontier.CrossingDate
public import Gacs.Paper.Frontier.CrossingCall
public import Gacs.Paper.Uniform.LiveFinalCommit
public import Gacs.Paper.Uniform.LiveFinalMask

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open Live.TailRails
variable {s : Level} {I : Ten.Input View} {cfg : Live.Config} {b : Bool}

def life (s : Level) (k : ℕ) (b : Bool) (x y : Thread) : Prop :=
  if k < tallyAt s then combined y b = combined x b else
  if k < installAt s then combined y b = combined x b ∧ checks y b = combined x b else
  if k < commitAt s then checks y b = checks x b ∧ pulses y b = checks x b else
  if k < doneAt s then pulses y b = pulses x b ∧ held y b = Live.elect (pulses x b)
  else held y b = held x b

theorem dates (v : Visit) (e : v.setup = 305) :
    first v.s = Protection.begin v + 3*v.passCost ∧
    commitAt v.s = Protection.endAt v ∧
    v.s.process < Protection.begin v := by
  rcases v with ⟨s,i,setup⟩
  dsimp only at e
  subst setup
  refine ⟨rfl,rfl,?_⟩
  have h := (stages s).1
  unfold Protection.begin Visit.refreshCost
  dsimp only
  omega

variable (member : I.center.head.member = true)
    (setup : cfg.setup = 305)
include member setup

theorem inside (march b : Bool) (l : first s ≤ I.center.head.age)
    (r : I.center.head.age < commitAt s) :
    life s I.center.head.age b I.center.old.narrow (result s cfg I march) := by
  let v := station s I cfg
  have entered : first s = Protection.begin v + 3*v.passCost := (dates v setup).1
  have exit : commitAt s = Protection.endAt v := (dates v setup).2.1
  have op : Protection.begin v ≤ I.center.head.age := by omega
  have cl : I.center.head.age < Protection.endAt v := by omega
  have sizes := relative s
  have delta : v.s.Q = s.Q := rfl
  rw [protectedRow member op cl]
  unfold life
  rw [show (⟨s,I.center.head.addr,cfg.setup⟩ : Visit) = v from rfl]
  have bottom : ¬ I.center.head.age - Protection.begin v < 3*v.passCost := by omega
  have cap : commitAt s = Protection.begin v + Protection.cut v := exit
  simp only [Protection.branch,ite_eq_right bottom]
  split
  next late =>
    have q : I.center.head.age - Protection.begin v + 2*v.s.Q < Protection.cut v := by omega
    rw [ite_eq_left q]
    exact TailRails.idle I b
  next late =>
    have q : ¬ I.center.head.age - Protection.begin v + 2*v.s.Q < Protection.cut v := by omega
    rw [ite_eq_right q]
    split
    next count =>
      have k : I.center.head.age - Protection.begin v + v.s.Q < Protection.cut v := by omega
      rw [ite_eq_left k]
      exact TailRails.tally I b
    next count =>
      have k : ¬ I.center.head.age - Protection.begin v + v.s.Q < Protection.cut v := by omega
      rw [ite_eq_right k]
      exact TailRails.install I b

end
end Gacs.Paper.Frontier.WorkBand.Crossing
