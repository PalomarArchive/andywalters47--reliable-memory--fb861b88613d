module

public import Gacs.Paper.Time19.PressureTriple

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

theorem backTriple : BackTriple := by
  intro seed g e c t cap clear pairs i a b h
  suffices ∀ n : ℕ, ∀ i : Address e.j.s, drift e.j.s i = n →
      ∀ a b t, t ≤ e.stop → steady e c t → (∀ u ≤ t, ∀ i k r, stands e c i u → closer e c i k r u → inStep e c i k u) → triple e c i a b t →
      ∃ (k : Address e.j.s) (u v w : Time), k.val = center e.j.s ∧ triple e c k u v w ∧ w ≤ t ∧
        a ≤ u+(drift e.j.s i:Time)*(2*e.j.s.high) from
      this _ i rfl a b t cap clear pairs h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z num x y v endAt ok two tri
    by_cases mid : z.val = center e.j.s
    · exact ⟨z,x,y,v,mid,tri,le_rfl,le_self_add⟩
    obtain ⟨k,r,close⟩ := lineage seed g e c v endAt ok z tri.top mid
    obtain ⟨u,w,d,prev,before,low⟩ := tri.inward seed endAt ok two close
    have step := close.drift tri.top
    have dec : drift e.j.s k < n := by omega
    obtain ⟨z',a',b',t',centered,found,early,cost⟩ := ih _ dec k rfl u w d
      (before.le.trans endAt) (ok.earlier before.le) (fun s l => two s (l.trans before.le)) prev
    refine ⟨z',a',b',t',centered,found,early.trans before.le,low.le.trans ?_⟩
    exact (add_le_add_left cost _).trans_eq (by rw [step];push_cast;ring)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
