module

public import Gacs.Paper.Time19.PressureVisibleBrother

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

theorem distAhead (left : stands e c i b) (right : stands e c k b)
    (adj : (col e.j c k.val b).core.val.addr.val =
      (col e.j c i.val b).core.val.addr.val + sign r)
    (lt : Thirteen.ahead (col e.j c i.val b).core.val (col e.j c k.val b).core.val) :
    drift e.j.s k = drift e.j.s i + 1 := by
  unfold Thirteen.ahead centerDist at lt
  rw [left.addr,right.addr] at lt adj
  change |i.val-center e.j.s| < |k.val-center e.j.s| at lt
  unfold drift
  cases r <;> simp [sign] at adj <;> rw [adj] at lt ⊢ <;> grind [abs_of_nonneg,abs_of_nonpos]

theorem clearMove (seed : Seeded) (ok : Ordered e c b) (left : stands e c i b)
    (right : stands e c k b) (free : ¬jam e c i b)
    (same : sameWork (col e.j c i.val b).core.val (col e.j c k.val b).core.val r)
    (sib : siblings (col e.j c i.val b).core.val (col e.j c k.val b).core.val r) :
    siblings (plus (col e.j c i.val b).core.val) (col e.j c k.val b).core.val r := by
  have young := left.earlyAge seed ok
  have age := (plus_age (x:=(col e.j c i.val b).core.val) young).1
  refine ⟨sib.1,sib.2.1,.inl ⟨?_,same.2⟩,sib.2.2.2.1,
    prospective seed ok left right young sib.2.2.2.2⟩
  rcases same.1 with ⟨near,timed⟩|⟨near,timed⟩
  · have step := distAhead left right same.2.1 near
    have order : (col e.j c k.val b).core.val.age.val =
        (col e.j c i.val b).core.val.age.val := by
      by_contra diff
      apply free
      refine ⟨k,right,.inr ⟨step,?_⟩⟩
      unfold datedAge
      unfold Thirteen.layer at timed
      omega
    exact .inl ⟨near,by unfold Thirteen.layer;rw [age,order];omega⟩
  have rev : (col e.j c i.val b).core.val.addr.val =
      (col e.j c k.val b).core.val.addr.val + sign (!r) := by
    rw [same.2.1,reverse_sign];ring
  have step := distAhead right left rev near
  have order : (col e.j c k.val b).core.val.age.val =
      (col e.j c i.val b).core.val.age.val + 1 := by
    by_contra diff
    apply free
    refine ⟨k,right,.inl ⟨step.symm,?_⟩⟩
    unfold datedAge
    unfold Thirteen.layer at timed
    omega
  exact .inr ⟨near,by unfold Thirteen.layer;rw [age,order];omega⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
