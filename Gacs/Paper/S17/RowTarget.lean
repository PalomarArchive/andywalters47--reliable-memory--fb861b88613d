module

public import Gacs.Paper.S17.EarlierOrigin
public import Gacs.Paper.S17.RoomEdge

/-! G → 16.1. Synchronize the actual ancestral coordinate, signed pitch walk and the label of the disputed site. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

/-- Choose the step sign from the actual two addresses. -/
theorem signed_reach (f g : ℤ) :
    ∃ n : ℕ, ∃ j, f+(n:ℤ)*sign j = g := by
  rcases le_total f g with k|k
  · exact ⟨(g-f).toNat,true,by simp only [sign,ite_true,mul_one]; omega⟩
  exact ⟨(f-g).toNat,false,by simp only [sign,Bool.false_eq_true,ite_false,mul_neg_one]; omega⟩

variable {S D : Type} {A : Scene s S D} {o : ℤ} {i k : ℕ}

/-- Every real member of the given origin exactly matches
some signed approach to the fixed target address. -/
theorem run_to (m : Gap15.belonging A o x t) (pos : innerAddr s (addrAt A ⟨x,t⟩))
    (dest : i < s.Q)
    (bound : |x-Nineteen.place s o i| ≤ (k:ℤ)*s.B)
    (phase : away (atCell A ⟨x,t⟩) k) :
    ∃ n ≤ k, ∃ j, RunTo A o x (Nineteen.place s o i) t j n := by
  obtain ⟨n,j,e⟩ := signed_reach (addrAt A ⟨x,t⟩) i
  have goto : Nineteen.place s o i = x+((n:ℤ)*sign j)*s.B := by
    have base : x-addrAt A ⟨x,t⟩*s.B = o := m.1
    unfold Nineteen.place
    rw [←e,←base]
    ring
  have g : |x-Nineteen.place s o i| = (n:ℤ)*s.B := by
    rw [goto]
    cases j <;> simp [sign]
  rw [g] at bound
  have small : n ≤ k := by
    have B : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
    exact_mod_cast le_of_mul_le_mul_right bound B
  refine ⟨n,small,j,m,pos,goto,?_,?_⟩
  · rw [e]
    unfold innerAddr
    omega
  unfold away at phase ⊢
  omega

/-- A legal member at the target realizes the protected
occupancy test with the correct residue. -/
theorem present_member {c : Controls r} {M : Ten.Rob L.S L.D}
    (actual : M.L = L.L)
    (m : Gap15.belonging (scene r h c M) o (Nineteen.place s o i) t)
    (d : Fifteen.Ground (scene r h c M)) (inside : i < s.Q) :
    atIndex r h o i t := by
  let z := Nineteen.place s o i
  have l : (atCell (scene r h c M) ⟨z,t⟩).kind.live := by rw [m.2]; trivial
  have present : M.L.present (h z t) := (d.letters _ l).1
  rw [actual] at present
  refine ⟨present,?_⟩
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have addr : (r.state (h z t)).addr.val = i := by
    have old : o+(i:ℤ)*s.B - (r.state (h z t)).addr.val*s.B = o := by
      rw [←c.observed]
      exact m.1
    exact mul_right_cancel₀ pos.ne' (by omega : _* (s.B:ℤ) = _*s.B)
  change (r.state (h z t)).addr.val % s.Q = i
  rw [addr,Int.emod_eq_of_lt (by omega) (by omega)]

end
end Gacs.Paper.Frontier
