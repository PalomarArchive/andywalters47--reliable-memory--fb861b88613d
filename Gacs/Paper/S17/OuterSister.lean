module

public import Gacs.Paper.S17.RimRuns
public import Gacs.Paper.S17.CutPeer

/-! G → F. At a paired face a physical sibling toward the disputed pitch must be another member of this origin, including through straddling. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- The adjacent flag of the actual input entails observation
of the immediately adjacent site, even with vacancies elsewhere. -/
theorem true_port (h : (Fields.nearby (A:=A) x t).adjacent j) :
    (Fields.nearby (A:=A) x t).side j = A.h (Gap15.near A x j) t := by
  simp only [Fields.nearby,Ten.neighborhood,Ten.port] at h ⊢
  split at h
  · rename_i d
    rw [dite_eq_left d]
    have eq : d.choose = Ten.shift x j A.M.B := (of_decide_eq_true h).1
    rw [eq]
    rfl
  contradiction

/-- A member's unsupported interior direction is exposed.
A supported direction reads the real outer cell and its load. -/
theorem pressure_or_bond (p : Gap15.Fields A)
    (mem : belonging A o x t)
    (inside : ¬endCell j (atCell A ⟨x,t⟩).toHead) :
    anyExposed (p.input (Fields.nearby (A:=A) x t)) ∨
    siblings (atCell A ⟨x,t⟩) (atCell A ⟨Gap15.near A x j,t⟩) j ∧
      (p.input (Fields.nearby (A:=A) x t)).side j = p.repair (A.h (Gap15.near A x j) t) := by
  let w := Fields.nearby (A:=A) x t
  let f := repairCells (p.input w)
  have here : f.center = atCell A ⟨x,t⟩ := congrArg Actor.toCell (p.actor _)
  by_cases pair : paired f j
  · have read : w.side j = A.h (Gap15.near A x j) t := true_port pair.1
    have side : f.side j = atCell A ⟨Gap15.near A x j,t⟩ := by
      change (p.repair (w.side j)).toActor.toCell = _
      rw [p.actor,read]
      rfl
    exact Or.inr ⟨here ▸ side ▸ pair.2,congrArg p.repair read⟩
  refine .inl ⟨j,(member_exposed f j (here.symm ▸ mem.2)).mpr ⟨pair,?_⟩⟩
  rwa [here]

/-- No time comparison across a cut is required for a member
which actually has a sibling in this interior direction. -/
theorem RimTests.outer (w : RimTests A o y j a b) (law : Table A)
    (cnt : i+1 ≤ 75) (start : beginRim s a ≤ t) (done : t ≤ b)
    (act : belonging A o ((ray s y j).place (i+1)) t)
    (bond : siblings (atCell A ⟨(ray s y j).place (i+1),t⟩)
      (atCell A ⟨(ray s y j).place i,t⟩) (!j)) :
    belonging A o ((ray s y j).place i) t := by
  let r := ray s y j
  have hot := (geared s a).trans_le start
  have late := (warmRim s a).1.trans hot
  have real (n : ℕ) (l : n ≤ 120) (live : (atCell A ⟨r.place n,t⟩).kind.live) :
      Twelve.legal (atCell A ⟨r.place n,t⟩).toHead :=
    (w.columns n l).legal law (by rw [(w.columns n l).high]; exact late) live
      (w.see n l _ ⟨le_self_add.trans late.le,done⟩)
  have adj := real _ (by omega) bond.1
  have peer := real _ (by omega) bond.2.1
  have edge := (w.geometry.inner (by omega) act).2 (Nat.succ_pos _)
  have eq := (same_colony bond).mpr edge
  have pos : r.place i = neighborSite s (r.place (i+1)) (!j) := by
    have x := w.aheadAt (i:=i)
    rw [Gap15.near,(w.columns 0 (by decide)).width] at x
    refine x.symm.trans ?_
    cases j <;> simp [Ten.shift,neighborSite,sign,sub_eq_add_neg,r]
  have aligned : Twelve.colony (r.place i) (atCell A ⟨r.place i,t⟩).toHead = o := by
    refine Eq.trans ?_ (((placed _ _ adj).1 act.2).trans act.1)
    have h := (adjacent_colony (r.place (i+1)) _ _ _).mpr eq
    rw [←pos] at h
    exact h.symm
  have good := (crossing_peer act.2 adj peer edge bond).resolve_right
    (w.older _ (by omega) t ⟨hot.le,done⟩ aligned)
  exact ⟨((placed _ _ peer).1 good).symm.trans aligned,good⟩

end
end Gacs.Paper.Seventeen.Locus
