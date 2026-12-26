module

public import Gacs.Paper.S17.FenceBack

/-! §17.2. No stray member in the opening can continue a deep grant after the observation interval. -/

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

/-- The scan includes the immediately adjacent column at
either end, even if the column's seat is off the regular grid. -/
theorem observe_next (loc : x ∈ I) (j : Bool) (time : u ∈ Set.Icc c b) :
    viewed A (near A x j) u :=
  w.scans _ (neighbor_charged f w.room' loc j u).inside u
    ⟨le_self_add.trans (w.warm.le.trans time.1),time.2⟩

/-- A certified exterior charge is impossible on either end. -/
theorem missing (guard : cleanCuts A I o a b) (end' : t ≤ b)
    (ext : outerRead A I o j c t 42) : False := by
  obtain ⟨x,h,k,u,r,wrong,old⟩ := ext
  exact w.outer guard (neighbor_charged f w.room' h j u) k r.1
    (r.2.trans end') wrong (old.more (by decide))

/-- A wrong member of the opening is shallow after the
complete 21-call depth lookback. -/
theorem shallow (guard : cleanCuts A I o a b) (loc : x ∈ I)
    (enough : c+42*A.M.P.upper ≤ t) (end' : t ≤ b)
    (bad : stray A o x t) (mem : (atCell A ⟨x,t⟩).kind = .member) (j : Bool) :
    depthAt A x t j ≤ delta := by
  by_contra! high
  exact w.missing guard end' (w.toScan.depth_out guard loc w.warm.le end' enough
    (fun _ l i _ rh => w.observe_next l i ⟨rh.1,rh.2.trans end'⟩) bad mem high)

/-- The sampled donor of any actual receipt inside the
opening after warm-up has the correct origin, even if the
donor lies outside the opening and even on a tie. -/
theorem giver (guard : cleanCuts A I o a b) (loc : x ∈ I)
    (enough : c+44*A.M.P.upper ≤ t) (end' : t ≤ b)
    (mem : (atCell A ⟨near A x j,t⟩).kind = .member)
    (send : (A.F (A.h (near A x j) t)).wish (!j) = .member) :
    Fifteen.baseAt A ⟨near A x j,t⟩ = o := by
  have prior : c ≤ t := le_self_add.trans enough
  have y : (atCell A ⟨near A x j,t⟩).kind.live := by rw [mem];trivial
  have head₀ := w.toScan.head_ok (w.observe_next loc j ⟨prior,end'⟩)
    (le_add_self.trans (w.warm.le.trans prior)) y
  by_contra fail
  have wrong : stray A o (near A x j) t :=
    ⟨y,fun no => fail ((((placed _ _ head₀).1 mem).symm).trans no)⟩
  by_cases inside : near A x j ∈ I
  · exact w.missing guard end' (w.toScan.wish_out inside w.warm.le end' enough
      (fun _ l i _ rh => w.observe_next l i ⟨rh.1,rh.2.trans end'⟩) guard wrong mem send)
  exact w.outer guard (neighbor_charged f w.room' loc j t) inside prior end' wrong (.inl mem)
end Fence

end
end Gacs.Paper.Seventeen
