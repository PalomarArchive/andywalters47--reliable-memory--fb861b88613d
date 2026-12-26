module

public import Gacs.Paper.Time19.PressureInk
public import Gacs.Paper.Time19.PressureLineage

/-! A steady germ colony has one color: every cell has the color of the cell next to it on the way to the center. -/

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
variable {c : ℤ} {i k : Address e.j.s} {b : Time}

theorem toCenter (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b) (st : stands e c i b) :
    ∃ m : Address e.j.s, m.val = center e.j.s ∧ stands e c m b ∧ ink e c i b = ink e c m b := by
  suffices ∀ n : ℕ, ∀ i : Address e.j.s, |i.val-center e.j.s|.toNat = n → stands e c i b →
      ∃ m : Address e.j.s, m.val = center e.j.s ∧ stands e c m b ∧ ink e c i b = ink e c m b from
    this _ i rfl st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i dist st
    by_cases mid : i.val = center e.j.s
    · exact ⟨i,mid,st,rfl⟩
    obtain ⟨k,r,out,pos,near,same⟩ := lineage seed g e c b cap clear i st mid
    have shorter : |k.val-center e.j.s|.toNat < n := by
      rw [←dist]
      unfold outward at out
      rw [st.addr] at out
      cases r <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,sign] at out pos <;>
        grind [abs_of_nonneg,abs_of_nonpos]
    obtain ⟨m,atMid,live,eq⟩ := ih _ shorter k rfl near
    exact ⟨m,atMid,live,same.trans eq⟩

theorem oneInk (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (a : stands e c i b) (d : stands e c k b) : ink e c i b = ink e c k b := by
  obtain ⟨m,atM,_,x⟩ := toCenter seed cap clear a
  obtain ⟨n,atN,_,y⟩ := toCenter seed cap clear d
  obtain rfl : m = n := Subtype.ext (atM.trans atN.symm)
  exact x.trans y.symm

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
