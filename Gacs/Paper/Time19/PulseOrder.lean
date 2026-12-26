module

public import Gacs.Paper.Time19.Memo

/-! The address-zero draw instruction after decoding the actual calendar. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Fifteen Gacs.Paper.Uniform
open Frontier.Caller Frontier.Caller.Field Stage WorkBand
open Live Live.Access Live.Desk Template Live.Systematic
open scoped Classical Template.Eval Control
noncomputable section

abbrev code305 := Live.Recover.Receiver.plan 305
def start (s : Level) := Wave.origin s 2
def cleared (s : Level) := start s + Eval.unit s

theorem originTime (s : Level) : s.compute ≤ start s := Nat.le_add_right _ _
theorem clearTime {s : Level} (budget : Draw.Budget code305 s) :
    start s < cleared s ∧ cleared s < pulse s := by
  unfold cleared start pulse Draw.pulse
  change 2 + 2*Draw.length code305 s + 2*s.Q ≤ Eval.unit s at budget
  change Wave.origin s 2 < Wave.origin s 2 + Eval.unit s ∧
    Wave.origin s 2+Eval.unit s < Wave.origin s 2 + (3*Eval.unit s+1+Draw.length code305 s)
  omega

theorem pulseTime (s : Level) : firstAge s = pulse s + 1 := rfl

def nextPair (s : Level) (n : ℕ) (z : Bool × Bool) (r : Bool) (count : ℕ) :=
  if n < cleared s then (false,false)
  else if n = pulse s ∧ z.1 = false ∧ count ≤ 130 then (true,r)
  else z

theorem atPulse {s : Level} (e : Draw.Budget code305 s) (n : ℕ)
    (lo : start s ≤ n) (hi : n < endAge s) (x : View)
    (addr : x.head.addr = 0) (mem : x.head.member = true) (age : x.head.age = n) :
    Live.sample ⟨s,x.head.addr,305⟩ x = nextPair s n (flags x.old) x.rand x.marchCount := by
  have len : 2*s.Q ≤ Draw.length code305 s := Nat.mul_le_mul_right _ (by unfold code305;omega)
  have high : n < Draw.endAge code305 s :=
    hi.trans_le (Nat.add_le_add_left len (firstAge s))
  have d := Wave.date_count s 0 n
  have stage := Draw.stage (i:=0) (t:=Wave.date s 0 n) e (by rw [d];exact lo) (by rw [d];exact high)
  rw [d] at stage
  obtain ⟨comp,round,tick,unit⟩ := stage
  have small : n - Wave.origin s 2 < Eval.unit s ↔ n < cleared s := by
    unfold start at lo;unfold cleared start;omega
  have now : n - Wave.origin s 2 = 3*Eval.unit s+1+Draw.length code305 s ↔ n = pulse s := by
    unfold start at lo
    change _ ↔ n = Wave.origin s 2 + (3*Eval.unit s+1+Draw.length code305 s)
    omega
  have he : (⟨s,0,305⟩ : Visit).code = Draw.length code305 s := rfl
  have gate : (3*Eval.unit s+1 < n - Wave.origin s 2 ∧ n = pulse s) ↔ n = pulse s := by
    have := (stages s).1
    change (3*Eval.unit s+1 < n-Wave.origin s 2 ∧ n = Wave.origin s 2 +
      (3*Eval.unit s+1+Draw.length code305 s)) ↔
      n = Wave.origin s 2 + (3*Eval.unit s+1+Draw.length code305 s)
    omega
  rw [Live.sample,addr,mem,age]
  simp only [Clock.tail,comp,round,tick,unit,he,Bool.not_true,show ((0:ℤ) != 0) = false by decide,
    beq_self_eq_true,Bool.false_or,Bool.true_and,Bool.false_eq_true,ite_false,decide_eq_true_eq,
    small,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',now,gate]
  rfl

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v : Time} {pivot : ℕ}

def saved (x : j.L.S) := flags (bank a.frame j.n x)

theorem oldWait (P : Tower) (n : ℕ) (i : Ten.Input (P.floor n).S)
    {z : (P.floor n).S} (step : Ten.produced (P.floor n).L (P.floor n).Tr i z) :
    (Frontier.Caller.Field.portsAt P n i).center.marchCount =
      (P.cell n i.center).2.marchWait.val := by
  cases n with
  | zero => erw [Tower.cell,oldTag step];rfl
  | succ => rfl

theorem sampled (b : Stretch j o lo hi pivot) (dt : t ∈ Set.Icc lo hi)
    (dv : v ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (WorkBand.point j o 0) t v)
    (low : start j.s ≤ heightAt j o 0 t) (high : heightAt j o 0 t < endAge j.s) :
    let y := WorkBand.point j o 0
    saved a j (j.h y v) = nextPair j.s (heightAt j o 0 t) (saved a j (j.h y t)) (j.L.L.rand (j.h y t)) (j.data y t).marchWait.val := by
  intro y
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  let input := readAt a j y t
  have view := cutView a j b on dt dv call
  have h := flagStep (n:=j.n) a call
    (show (j.data y v).kind.live from by rw [(b.identified on dv).1]; decide)
    (Ballot.notCut b.strip on b.time _ dt).ne
  refine h.trans ((atPulse (charge a j) _ low high (Frontier.Caller.Field.sampleAt a j o 0 t).center view.addr view.member view.day).trans ?_)
  rw [view.old,show (Frontier.Caller.Field.sampleAt a j o 0 t).center.rand = _ from oldRand a.frame j.n input,
    show (Frontier.Caller.Field.sampleAt a j o 0 t).center.marchCount = _ from oldWait a.frame j.n input call]
  rfl

end
end Gacs.Paper.Frontier.Time19
