module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.BankPorts
public import Gacs.Paper.Uniform.LiveOutside
public import Gacs.Paper.Uniform.LiveQuietBase

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
def visit (s : Level) (i : ℕ) : Visit := ⟨s,i,305⟩
def order : Option Need → Orders
  | none => {}
  | some u => scalarJob u (Recover.Receiver.program u).narrow

def EffectAt (o : ℤ) (i : ℕ) (t v : Time) (u : Orders) :=
  ∀ k, own k → u.put = none → u.move k = none →
    plane j o v i k = actBit (operand (sampleAt a j o i t)) (plane j o t i k) (u.action k)

theorem count (ok : own k) : k < Live.Ribbon.count := by
  have := Pulse.bound ok; unfold Slot.boxes at this; unfold Live.Ribbon.count; omega

theorem action (z : Ten.Input View) (u : Orders) (ok : own k)
    (p : u.put = none) (m : u.move k = none) :
    TailRails.lanes z u k = actBit (operand z) (z.center.old.narrow k) (u.action k) := by
  have h : Live.Ribbon.stored k = true := decide_eq_true (Or.inl (Pulse.bound ok))
  unfold operand
  simp [TailRails.lanes,weave,h,Live.visible,m,p,Live.screened]

theorem link (s : Level) (I : Ten.Input Card) (u : own k) :
    clearAt (Gacs.Paper.Uniform.Live.Deck23.lanesOf s I {}) k := by
  refine ⟨(Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).1,?_⟩
  let j := k / 2
  let b := decide (k%2 = 1)
  have d : ∀ l r f, j ≠ Live.track l r f := by
    intro l r f
    have e : Live.track l r f < 40 := by cases l <;> cases r <;> cases f <;> decide
    have c : 32 ≤ Live.track l r f := by cases l <;> cases r <;> cases f <;> decide
    unfold own at u
    unfold j;omega
  have n : Slot.box j b = k := by
    unfold Slot.box b j
    by_cases e : k%2=1
    · rw [decide_eq_true e,Bool.toNat_true];omega
    rw [decide_eq_false e,Bool.toNat_false];omega
  have z : Mail.code (Gacs.Paper.Uniform.Live.Deck23.lanesOf s I {}) j b = Mail.idle := by
    simp only [Gacs.Paper.Uniform.Live.Deck23.lanesOf,List.foldl,Mail.changed,ite_eq_right (d _ _ _)]
    rfl
  unfold Mail.code at z
  rw [n] at z
  exact Prod.mk.inj z

theorem noMirror {o : Orders} (h : clearAt o k) : clearAt (Live.mirror o) k := by
  simp [clearAt,Live.mirror,h.2.1,h.2.2]

theorem noRow {o w : Orders} (h : clearAt o k) (m : w.move k = none) :
    (Live.merge o w).put = none ∧ (Live.merge o w).move k = none ∧
      (Live.merge o w).action k = w.action k := by
  cases e : w.action k <;> simp only [Live.merge,e,m,h.1,h.2.1,h.2.2,and_self]

theorem shadow (z : Ten.Input View) (s : Level) (u : Orders) (ok : own k)
    (m : u.move k = none) :
    TailRails.lanes z (Live.merge (mirror (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports z View.card) {})) u) k =
      actBit (operand z) (z.center.old.narrow k) (u.action k) := by
  obtain ⟨e,h,y⟩ := noRow (noMirror (link s (ports z View.card) ok)) m
  rw [action z _ ok e h,y]

theorem before {s : Level} {z : Ten.Input View} {u : Option Need} (adv : Bool)
    (member : z.center.head.member = true) (day : s.compute ≤ z.center.head.age)
    (early : z.center.head.age + 1 < s.process)
    (task : (TailRails.station s z (cfg s)).compute (Live.clock s z.center.head.age) =
      {pending := u}) (ok : own k) (m : (order u).move k = none) :
    TailRails.result s (cfg s) z adv k =
      actBit (operand z) (z.center.old.narrow k) ((order u).action k) := by
  have close : (Live.clock s z.center.head.age).closing = false := decide_eq_false (by omega)
  have job : (TailRails.station s z (cfg s)).issue (cfg s).upperUtility
      z.center.head z.center.old.votes.order = {pending := u} := by
    rw [Visit.issue,ite_eq_right (fun h => (show z.center.head.age < s.process by omega).not_ge h.1),
      ite_eq_left member]
    exact task
  unfold TailRails.station at job
  dsimp only [TailRails.result]
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_late _ _ _ _ _ _ _ day]
  dsimp only [rawIssue]
  rw [job,Protection.before (show z.center.head.age < s.process by omega)]
  simp only [show ((cfg s).mode == Reading.guarded) = true from rfl,member,ite_true,Live.hold,close,Bool.false_and,Bool.false_eq_true,ite_false,
    Gacs.Paper.Uniform.Live.Deck23.stage_late _ _ day]
  cases u <;> exact shadow z s _ ok m

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
variable (l : lo < q) (h : v ≤ hi) (call : PhysicalRead j.A (point j o i) q v)
include b on l h call

theorem early {u : Option Need} (day : j.s.compute ≤ heightAt j o i q)
    (close : heightAt j o i q + 1 < j.s.process)
    (task : (visit j.s i).compute (Live.clock j.s (heightAt j o i q)) = {pending := u}) :
    EffectAt a j o i q v (order u) := by
  have y := observed a j b on l h call
  obtain ⟨adv,out⟩ := y.out
  intro k ok _ mv
  refine ((out k (count ok)).trans (before (s:=j.s) adv y.member (by rw [y.day];exact day)
    (by rw [y.day];exact close) ?_ ok mv)).trans ?_
  · rw [TailRails.station,y.addr,y.day];exact task
  · rw [y.old]; rfl

def branch (s : Level) (i d : ℕ) := Protection.branch (TailRails.limit s (cfg s))
  Recover.Receiver.program (visit s i) (d-Protection.begin (visit s 0))

theorem late (day : Protection.begin (visit j.s 0) ≤ heightAt j o i q)
    (last : heightAt j o i q < Protection.endAt (visit j.s 0)) :
    EffectAt a j o i q v (branch j.s i (heightAt j o i q)) := by
  have y := observed a j b on l h call
  obtain ⟨adv,out⟩ := y.out
  intro k ok p mv
  have f := TailRails.protectedRow (cfg:=cfg j.s) (s:=j.s) y.member
    (by rw [y.day];exact day) (by rw [y.day];exact last) adv
  rw [y.addr,y.day] at f
  refine ((out k (count ok)).trans (congrFun f k)).trans ?_
  refine (action (sampleAt a j o i q) _ ok p mv).trans ?_
  rw [y.old]; rfl

end
end Gacs.Paper.Frontier.WorkBand.Banks
