module

public import Gacs.Paper.Time19.PressureAnchorGoal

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

theorem meter : Meter := by
  intro seed g e c b ok k mid st A positive early
  obtain ⟨a,past,old,age⟩ := witnessed seed ok.cap ok.clear st mid A early
  let y := body e.j c k.val
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → stands e c k t → datedAge e c k t = A →
      ∃ q ≤ b, switch e.j.h y q ∧ stands e c k q ∧ datedAge e c k q = A ∧
        (col e.j c k.val q).marchWait.val = p₁ from this _ a rfl past old age
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date upper live now
    obtain ⟨v,prior,sw,eq,last⟩ := Thirteen.latest e.j.ground.regular.right
      e.j.ground.regular.finite y t
    change e.j.h y t = e.j.h y v at eq
    have ageV : datedAge e c k v = A := (datedAge.eq (i:=k) (c:=c) eq.symm).trans now
    have still := live.since prior last
    have vb := prior.trans upper
    obtain ⟨_,q,_,before,older,_,_,_,present,act,hist,_⟩ := effortSwitch seed (ok.before vb) still sw
    have germ : (col e.j c k.val q).kind = .germ := by
      refine (previousKind act present still.on).resolve_right ?_
      intro lat
      have born := birthReach seed (vb.trans ok.cap) (ok.clear.earlier vb) still act lat hist
      have fresh := (born.resolve_right (fun off => off.1 mid)).2
      omega
    by_cases same : (march (cells (atCol e.j c k.val q)) (atCol e.j c k.val q).center.2.marchWait).1 =
        (cells (atCol e.j c k.val q)).center
    · have oldQ : stands e c k q := hist.stood still ⟨germ,
        (congrArg Subtype.val (captured act germ still.on).1).symm.trans still.addr⟩
      have oldAge := (marchData act germ still.on).1
      rw [same] at oldAge
      have ageQ : datedAge e c k v = datedAge e c k q := congrArg Fin.val oldAge
      exact ih _ (older.trans_le ((Nat.floor_mono prior).trans_eq date)) q rfl
        (before.le.trans vb) oldQ (ageQ.symm.trans ageV)
    exact ⟨v,vb,sw,still,ageV,congrArg Fin.val
      ((marchData act germ still.on).2.trans (marchPaid same))⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
