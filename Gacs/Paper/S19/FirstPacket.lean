module

public import Gacs.Paper.S19.ClockGate

/-! §19.5 and §20.3. An admissible entry or a completed cut cannot miss its first settled packet. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S) (x : ℤ)

variable {r h x} {z u v t : Time}

/-- Use the earliest real candidate, not a postulated switch
date. The bound is inclusive at the anchor and at one upper
period. Intermediate eligible rows need not remain eligible. -/
theorem first_packet (d : discrete h) (start : candidate r h x z)
    (gate : anchor r h x z) (order : z ≤ v) (near : v ≤ z+s.next.high)
    (end' : candidate r h x v) (fit : patient r h x v) :
    ∃ c, z ≤ c ∧ c ≤ v ∧ captures r h x c ∧
      ∀ w, z ≤ w → w < c → candidate r h x w → ¬patient r h x w := by
  let P (n : ℕ) := z ≤ (n:Time) ∧ candidate r h x n ∧ patient r h x n
  obtain ⟨k,rfl⟩ := grid_candidate r h x d end'
  have e : ∃ n, P n := ⟨k,order,end',fit⟩
  let n := Nat.find e
  have here : P n := Nat.find_spec e
  have limit : (n:Time) ≤ k := Nat.cast_le.mpr
    (Nat.find_min' e (show P k from ⟨order,end',fit⟩))
  have first (u : Time) (a : z ≤ u) (b : u < n) (c : candidate r h x u)
      (f : patient r h x u) : False := by
    obtain ⟨i,rfl⟩ := grid_candidate r h x d c
    exact Nat.find_min e (m:=i) (Nat.cast_lt.mp b) ⟨a,c,f⟩
  exact ⟨n,here.1,limit,⟨here.2.1,here.2.2.settled,z,here.1,limit.trans near,start,gate,first,here.2.2⟩,first⟩

/-- A later eligible candidate can only replace this packet
with another true capture. The new word cannot come from an
earlier cohort, and reading it does not require knowing its contents. -/
theorem captured_since (d : discrete h) (start : candidate r h x z)
    (gate : anchor r h x z) (link : linkedDates r h x z t)
    (before : z ≤ u) (eligible : candidate r h x u) (fit : patient r h x u)
    (on : u ≤ t) (near : t ≤ z+s.next.high) :
    ∃ c, z ≤ c ∧ currentWord r h x c t := by
  obtain ⟨c,a,b,k,_⟩ := first_packet d start gate before (on.trans near) eligible fit
  have bound : t ≤ c+2*s.next.high := near.trans (add_le_add a (by rw [two_mul];exact le_self_add))
  have paid : supported r h x c t :=
    ⟨k,b.trans on,bound,link.start_at a k.1⟩
  obtain ⟨i,ci⟩ := grid_candidate r h x d k.1
  have nonempty : (commits r h x t).Nonempty := ⟨i,(in_commits ..).mpr (ci ▸ paid)⟩
  have latest := last_capture d nonempty
  exact ⟨_,a.trans (le_of_not_gt (fun wrong => latest.2 c wrong paid)),latest⟩

end
end Gacs.Paper.Nineteen
