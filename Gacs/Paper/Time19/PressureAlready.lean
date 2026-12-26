module

public import Gacs.Paper.Time19.PressureNoNewBid

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem priorField (seed : Seeded) (ok : Ordered e c b) (h : Counting e c k u)
    (ub : u ≤ b) (st : stands e c i b) (young : datedAge e c i b ≤ datedAge e c k u) :
    stands e c i u := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → u ≤ t → t ≤ b →
      ∀ i, stands e c i t → datedAge e c i t ≤ datedAge e c k u → stands e c i u from
    this _ b rfl ub le_rfl i st young
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date lo hi z live small
    by_cases mid : z.val = center e.j.s
    · obtain rfl : z = k := Subtype.ext (mid.trans h.mid.symm)
      exact h.read.1
    obtain ⟨q,older,qt,price,present,act,hist⟩ := historyStep seed (ok.before hi) live
    have early := qt.le.trans hi
    have prev := ih _ (older.trans_eq date) q rfl
    rcases previousKind act present live.on with old|born
    · have was : stands e c z q := hist.stood live ⟨old,
        (congrArg Subtype.val (captured act old live.on).1).symm.trans live.addr⟩
      rcases le_total q u with head|past
      · exact ok.clear.stay seed ok.cap was head ub
      exact prev past early z was
        ((agesForward seed (hi.trans ok.cap) (ok.clear.earlier hi) was qt.le).trans small)
    obtain ⟨p,r,_,was,age,order⟩ := birthOffer seed (ok.before hi) live act born hist mid
    have old := age.symm.trans_le small
    exact (noNewBid seed ok h ub early was (lo.trans price.le) old
      (fun earlier => prev earlier early p was old) order).elim

theorem already : Already := by
  intro seed g e c b ok k u i history
  obtain ⟨h,lo,old,age⟩ := history
  exact priorField seed ok h lo old.1 age.le

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
