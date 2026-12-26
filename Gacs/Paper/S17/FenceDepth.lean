module

public import Gacs.Paper.S17.ScarAll
public import Gacs.Paper.S17.CutPeer
public import Gacs.Paper.S17.Skim

/-! §17.2. Qualify the Watch trace by actual read times and preserve the colony name at every live hop. -/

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
open Gap15 (near viewed producedAt)
variable {j : Bool} {n : ℕ} {o : ℤ} {u : Time}

/-- A wrong projected origin at a live site, including a
possible extension or a held reader just before a cut. -/
def stray (A : Scene s S D) (o x : ℤ) (t : Time) :=
  (atCell A ⟨x,t⟩).kind.live ∧ Twelve.colony x (atCell A ⟨x,t⟩).toHead ≠ o

/-- Retain the physical update in the predecessor supplied by
Watch-depth. The parent can be an older actor before Finish. -/
theorem watched (q : Ground A) (w : liveWatch A) (c : viewed A x t)
    (m : (atCell A ⟨x,t⟩).kind.live) (e : A.M.P.upper ≤ t)
    (l : n+1 < depthAt A x t j) :
    ∃ u, u < t ∧ t < u+2*A.M.P.upper ∧ producedAt A x u t ∧
      n < depthAt A (near A x j) u j ∧
      siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x j,u⟩) j ∧
      ¬endCell j (atCell A ⟨x,u⟩).toHead := by
  obtain ⟨u,a,b,y,_⟩ := reads_back q c m e
  have cap := ((A.F (A.h x t)).depth j).property.2
  unfold depthAt at l
  have k := (w (atTime A.h u) x _ y m j).1
  have test := k.high (l.trans_le cap) l
  obtain ⟨⟨⟨adj,sib⟩,ne⟩,d⟩ := test
  change (view A.M.L A.F A.M.B (atTime A.h u) x).adjacent j at adj
  have eq := (location A.M.L A.F adj).2.2
  unfold basis at sib
  dsimp only at sib
  rw [eq] at sib d
  exact ⟨u,a,b,y,d,sib,ne⟩

/-- One interior sibling hop preserves a wrong projected
origin, including an old-to-young pair. -/
theorem stray.pair (h : stray A o x u) (width : A.M.B = s.B)
    (kin : siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x j,u⟩) j)
    (e : ¬endCell j (atCell A ⟨x,u⟩).toHead) : stray A o (near A x j) u := by
  have off : index (atCell A ⟨near A x j,u⟩).toHead =
      index (atCell A ⟨x,u⟩).toHead + sign j := by
    rcases kin.2.2.1 with k|k
    · exact (Twelve.boundary j _ _ k.2.1).mpr e
    exact k.address
  refine ⟨kin.2.1,?_⟩
  unfold Twelve.colony
  rw [off,show near A x j = x+sign j*s.B by
    cases j <;> simp [Gap15.near,Ten.shift,sign,width,sub_eq_add_neg],
    add_mul,add_sub_add_right_eq_sub]
  exact h.2

end
end Gacs.Paper.Seventeen
