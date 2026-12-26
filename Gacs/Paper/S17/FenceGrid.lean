module

public import Gacs.Paper.S17.FenceClear
public import Gacs.Paper.S17.Relay

/-! §17.2. All late members near a protected opening are on the intended grid, including possible off-grid obstacles. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

omit w in
/-- The true opening and a two-pitch margin have room for
the load carried by any actor, without a fresh-zero assumption. -/
theorem near_charged (room : healSpan+2 ≤ K) (y : ℤ) (inside : y ∈ I)
    (close : |x-y| ≤ 2*(A.M.B:ℤ)) (t : Time) : chargedAt f I K x t := by
  refine ⟨y,inside,(add_le_add_left close _).trans ?_⟩
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := load_bound f ⟨x,t⟩
  omega

/-- The origin assertion is about the full raw address, not
just its residue, because the tested member is legal. -/
theorem based (guard : pass A I o K a c b) (kill : Purging A)
    (loc : chargedAt f I K x t) (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : member A x t) : Fifteen.baseAt A ⟨x,t⟩ = o := by
  have active : (atCell A ⟨x,t⟩).kind.live := by
    rw [show (atCell A ⟨x,t⟩).kind = .member from mem];trivial
  have date := w.warm.le.trans (le_self_add.trans late)
  have legal := w.toScan.head_ok (w.scans _ loc.inside _ ⟨le_self_add.trans date,end'⟩)
    (le_add_self.trans date) active
  refine ((placed x _ legal).1 mem).symm.trans ?_
  by_cases inside : x ∈ I
  · exact w.cleared guard kill inside late end' active (.inl mem)
  by_contra fail
  exact w.outside guard loc inside (le_self_add.trans late) end' ⟨active,fail⟩ (.inl mem)

/-- The actual aligned member has its physical address. -/
theorem indexed (guard : pass A I o K a c b) (kill : Purging A)
    (loc : chargedAt f I K (Seventeen.baseAt A o n) t)
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : member A (Seventeen.baseAt A o n) t) :
    (A.F (A.h (Seventeen.baseAt A o n) t)).addr.val = (n:ℤ) := by
  have h := w.based guard kill loc late end' mem
  change o+(n:ℤ)*A.M.B-(A.F (A.h (Seventeen.baseAt A o n) t)).addr.val*s.B = o at h
  rw [←w.width] at h
  have pos : 0 < (A.M.B:ℤ) := by exact_mod_cast A.M.width
  exact mul_right_cancel₀ pos.ne' (by omega : (A.F (A.h (Seventeen.baseAt A o n) t)).addr.val*
    (A.M.B:ℤ) = n*A.M.B)

/-- An actual neighboring member has integral displacement
from every pitch of the corrected row. -/
theorem offset (guard : pass A I o K a c b) (kill : Purging A)
    (room : healSpan+2 ≤ K) (inside : Seventeen.baseAt A o n ∈ I)
    (close : |x-Seventeen.baseAt A o n| ≤ 2*(A.M.B:ℤ))
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : member A x t) : ∃ k : ℤ, x-Seventeen.baseAt A o n = k*A.M.B := by
  have h := w.based guard kill (near_charged room _ inside close _) late end' mem
  change x-(A.F (A.h x t)).addr.val*s.B=o at h
  rw [←w.width] at h
  exact ⟨(A.F (A.h x t)).addr.val-n,by rw [sub_mul,Seventeen.baseAt];omega⟩
end Fence

end
end Gacs.Paper.Seventeen
