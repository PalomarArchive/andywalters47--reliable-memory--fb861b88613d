module

public import Gacs.Paper.Frontier.ReceiptLeaseAges
public import Gacs.Paper.Uniform.LiveSend

/-! §18.4. Physical age and action witnesses for the bounded leading reservation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Template
open Fourteen Fifteen Seventeen Stage
namespace Reserved

theorem held : Hold := by
  intro s i k f z mem young endp atZ farther gap ok a b
  have one : i.center.here.addr ≠ Live.endAddr s (!k) := by
    rw [endp]
    have q := (stages s).1
    cases k <;> simp [Live.endAddr] <;> omega
  have reserve : reserveHead s .guarded i k f z = true := by
    simp [reserveHead,endp,farther,gap,ok,a,b,show (Reading.guarded == Reading.guarded) = true from rfl]
  simp [Live.edit, Live.post, mem, Nat.not_le.mpr young, atZ, one, reserve,show (Reading.guarded == Reading.literal) = false from rfl]

theorem ordinary : Outside := by
  intro s md i k f h
  have clear : ∀ z, i.center.mail k false f = some z → reserveHead s md i k f z = false := by
    intro z old
    rcases h with h|h|h|h
    · simp [reserveHead,h,show (Reading.literal == Reading.guarded) = false from rfl]
    · simp [reserveHead,h]
    · cases r : (incoming s i k false f).letter with
      | none => contradiction
      | some => simp [reserveHead,r]
    rcases h z old with h|h|h|h
    · simp [reserveHead,h]
    · simp [reserveHead,h]
    · simp [reserveHead,Nat.not_le.mpr h]
    simp [reserveHead,Nat.not_le.mpr h]
  cases h' : i.center.mail k false f with
  | none => simp only [Live.post,base,h']
  | some z => simp only [Live.post,base,h',clear z h',Bool.false_eq_true,↓reduceIte]

theorem expiry : Timed := by
  intro p e j o a b w t i n body on late young room last k f z x y hw ht keep old
  have rise := body.leaseRise on late young room last
  have dated : z.posted ≤ x.center.here.age + 2*j.s.Q := by
    simp only [reserveHead,Bool.and_eq_true,decide_eq_true_eq] at keep
    exact keep.2
  apply ordinary
  refine .inr (.inr (.inr ?_))
  intro p next
  obtain rfl := Option.some.inj (next.symm.trans old)
  exact .inr (.inr (.inl (by omega)))

theorem clocked : LeaseTarget :=
  ⟨held,ordinary,expiry,fun m md k f => ⟨sending m md k f⟩⟩


end Reserved

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


