module

public import Gacs.Paper.Time19.PressureWidthDominates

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
variable {f : ℕ → ℕ}

theorem endpointAt (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i b) (r : Bool) :
    ∃ k : Address e.j.s, stands e c k b ∧ k.val = limitAt e c i b r := by
  let dist (z : Address e.j.s) (v : Time) := |limitAt e c z v r-z.val|.toNat
  suffices ∀ n : ℕ, ∀ t ≤ b, ∀ i : Address e.j.s, stands e c i t → dist i t = n →
      ∃ k : Address e.j.s, stands e c k b ∧ k.val = limitAt e c i t r from
    this _ b le_rfl i st rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u before z live depth
    rcases (endpointTrace seed g e c b cap clear u before z live r).1 with same|⟨k,q,pos,lt,old,eq,_⟩
    · exact ⟨z,clear.stay seed cap live before le_rfl,same.symm⟩
    have older := lt.le.trans before
    have limits := (old.ready seed clear cap older).2.2.2
    have shorter : dist k q < n := by
      rw [←depth]
      unfold dist
      rw [←eq]
      rw [old.addr] at limits
      cases r <;> simp only [limitAt,sign,Bool.false_eq_true,ite_true,ite_false] at pos ⊢ <;>
        grind [abs_of_nonneg,abs_of_nonpos]
    obtain ⟨w,now,label⟩ := ih _ shorter q older k old rfl
    exact ⟨w,now,label.trans eq⟩

theorem reportBound (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (book : records e c b f) (pairs : ∀ u ≤ b, pairedAt e c u)
    (st : stands e c i b) (mid : k.val = center e.j.s) :
    reading e c i b ≤ 2*sizeAt e c k b+1 := by
  have height (r : Bool) : |limitAt e c i b r - center e.j.s|.toNat ≤ sizeAt e c k b := by
    obtain ⟨j,current,eq⟩ := endpointAt seed cap clear st r
    rw [←eq]
    exact reachBound seed cap clear book pairs current mid
  have count := (complete.mp (st.ready seed clear cap le_rfl)).2.count
  change (reading e c i b:ℤ) = population (col e.j c i.val b).ends at count
  have l := height false
  have r := height true
  unfold limitAt at l r
  unfold population measureSize at count
  have left := neg_le_abs (limitAt e c i b false - center e.j.s)
  have right := le_abs_self (limitAt e c i b true - center e.j.s)
  unfold limitAt at left right
  omega

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
