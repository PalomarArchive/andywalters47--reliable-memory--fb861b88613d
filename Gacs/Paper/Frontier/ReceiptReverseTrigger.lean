module

public import Gacs.Paper.Frontier.ReceiptReverseSeal

/-! §18.1. One sustained exposure induces another at the preceding site, within two of that site's own calls. If already occupied the new exposure starts on the first call. Otherwise the second posts from empty. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

local notation "L" => lane A axis takeAt
variable {b d : Time} (run : Service A axis takeAt lo hi q)
include run

theorem endures (quick : Quick A (axis i) lo hi) (index : 0 ≤ i ∧ i < q)
    (start : lo ≤ b) (bound : b ≤ hi) (born : switch A.h (axis i) b)
    (tag : L b i = some p) (own : p.home = i)
    (absent : ∀ v, b ≤ v → v ≤ hi → v ≤ b+A.M.P.lower/16 → L v (i+1) ≠ some p) :
    Signal A axis takeAt hi i b := by
  have col := run.run i index.1 (by omega)
  refine ⟨bound,born,?_⟩
  intro u early late hot
  refine ⟨p,?_,own⟩
  refine two col quick (p := fun z => takeAt i z = some p) start born tag ?_ early late hot
  intro r t after soon next last seen
  have active := run.step i index.1 (by omega) r t (start.trans after.le) last seen
  have on : L r i = some p :=
    (congrArg (takeAt i)
      (throughout col.ground.regular.right next after.le seen.before)).trans tag
  exact active.waitFor on (by omega) (absent r after.le (seen.before.le.trans last) soon)

variable (inside : 0 ≤ i ∧ i+1 < q)
    (first : lo+A.M.P.upper ≤ b) (lit : Signal A axis takeAt hi (i+1) b)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower) (quick : Quick A (axis i) lo hi)
    (began : Seven.nextSwitch A.h (axis i) b d) (bound : d ≤ b+A.M.P.upper)
    (next : Seven.nextSwitch A.h (axis i) d t) (ending : t ≤ hi)
include inside first lit ratio quick began bound next ending

set_option maxHeartbeats 550000 in
theorem prompted (flame : Enabled A axis takeAt lo hi q)
    (budget : b+A.M.P.upper ≤ hi) :
    Signal A axis takeAt hi i d ∨ Signal A axis takeAt hi i t := by
  have col := run.run i inside.1 (by omega)
  have low := (le_self_add.trans first).trans began.1.le
  obtain ⟨r,dr,soon,tap⟩ := call col quick low ending began.2.1 next
  have right := tap.before.le.trans ending
  have left := low.trans dr.le
  have span : d+A.M.P.lower/16 < b+2*A.M.P.lower := by
    refine (add_le_add_left bound _).trans_lt ?_
    rw [add_assoc]
    exact add_lt_add_right (earlyEnough A ratio) _
  obtain ⟨a,seen,home⟩ := lit.owned r (began.1.trans dr).le right (soon.trans_lt span)
  have here := run.step i inside.1 (by omega) r t left ending tap
  have prior : L r i = L d i :=
    congrArg (takeAt i) (throughout col.ground.regular.right next dr.le tap.before)
  cases cur : L d i with
  | some z =>
    have eq := prior.trans cur
    have passed := (here.old eq).passed
    have atHome : z.home = i := by
      rcases here.ahead z a eq seen with (same|after)|terminal
      · rw [same] at passed; omega
      · omega
      omega
    exact .inl (endures run quick (by omega) low (next.1.le.trans ending) began.2.1 cur atHome
      (fun _ off high date => Signal.other lit atHome (began.1.le.trans off)
        high (date.trans_lt span)))
  | none =>
    obtain ⟨z,eq,own⟩ := (flame i inside.1 (by omega) r t left ending tap
      (prior.trans cur)).mpr (.inr ⟨a,seen,home⟩)
    exact .inr (endures run quick (by omega) (left.trans tap.before.le) ending next.2.1 eq own
      (fun _ off high date => shielded run inside first lit ratio began bound next ending
        cur budget own off high date))

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
