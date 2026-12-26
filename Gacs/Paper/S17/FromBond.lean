module

public import Gacs.Paper.S17.Pursuit
public import Gacs.Paper.S17.PathSample

/-! G → F. A cut-free grant search is a special case of the supporting chain allowed to straddle. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- A member's unwrapped address is its actual residue. -/
theorem RunTo.asApproach (r : RunTo A o x y t j i) :
    Approach A o x y t j i := by
  have eq : residue A x t = addrAt A ⟨x,t⟩ := Int.emod_eq_of_lt r.inner.1 r.inner.2
  refine ⟨?_,r.reaches,?_⟩ <;> rw [eq]
  · exact r.member.1
  exact r.inside

/-- Retaining all the actual siblings and dropping the cut
margin gives a joined walk over the same sites. -/
theorem Bond.asJoined {n : ℕ} (r : Bond A o y z t j n x i) :
    JoinedRun A o y z t j n x i := by
  induction r with
  | last => exact .last
  | move k h _ ih => exact .move k.asApproach k.member h ih

/-- A prepaid anchor supplies an actual pursuit. The edge
itself has the full backward margin. -/
theorem from_anchor (k : Frontier.anchored A a o y t b m) :
    ∃ e : Pursuit A o y a t b, away (atCell A ⟨e.edge,t⟩) m := by
  obtain ⟨r,k,d,h,path,bill,short,_,now,z,j,warm,pay,n,sh,_,pos,run,link⟩ := k
  have start : Approach A o r.x y t j d := by
    clear h path
    generalize r.x = x at link ⊢
    cases link with
    | last => exact run.asApproach
    | move k _ _ => exact k.asApproach
  exact ⟨⟨r,k,d,n,z,j,warm,bill,pos,sh,short,start,run.asApproach,now,
    link.asJoined,h,path⟩,pay⟩

end
end Gacs.Paper.Seventeen.Locus
