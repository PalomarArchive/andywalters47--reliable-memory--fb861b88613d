module

public import Gacs.Paper.Gap15.Adjacent

/-! G, §§15.12, 15.16. Relate an unmarked reopening to physical loss or concealment of a previous neighbor. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x : ℤ} {i z r : Time} {j : Bool}

def shadow (A : Scene s S D) (x : ℤ) (j : Bool) (t : Time) :=
  ∃ y, Ten.straddles x (near A x j) y ∧ A.h y t ∈ A.M.L.bad

/-- A physical sibling one width away and no bad site in the
open intervening segment imply the observed pairing test. -/
theorem visiblePair (g : Ground A) (p : Fields A)
    (h : neighborsAt A x j r) (clear : ¬shadow A x j r) :
    Thirteen.paired (repairCells (p.input (Fields.nearby (A := A) x r))) j := by
  have d : Ten.neighbor A.M.L A.M.B (atTime A.h r) x j (near A x j) := by
    refine ⟨(g.letters _ h.1).1,(g.letters _ h.2.1).1,?_,
      fun y f e => clear ⟨y,f,e⟩⟩
    have k := A.M.width
    cases j <;> simp [near,Ten.shift,Ten.nearSide] <;> omega
  have port := Ten.port_of_neighbor A.M.L (g.regular.legal r) d
  have e : (Fields.nearby (A := A) x r).adjacent j = true := by
    change (Ten.port _ _ _ _ _).2 = true
    rw [port]
    exact decide_eq_true ⟨rfl,g.fitting _ _ h.2.2.2.1⟩
  refine ⟨e,?_⟩
  have n := contactSite (A := A) e
  let u := Fields.nearby (A := A) x r
  change siblings (p.repair u.center).toActor.toCell
    (p.repair ((Fields.nearby (A := A) x r).side j)).toActor.toCell j
  rw [p.actor,p.actor,n]
  exact h

/-- The late-clearance alternative requires a real pair loss
on some side, or a newly masked port, strictly within two
upper periods. All three dates refer to one local write. The last
alternatives are a dying neighbor or a zero load at the later read. -/
theorem Reopen.loss (h : Reopen p x i z r)
    (k : (atCell A ⟨x,i⟩).kind = .member)
    (l : 0 < addrAt A ⟨x,i⟩) (e : addrAt A ⟨x,i⟩+1 < s.Q)
    (g : Ground A) :
    ∃ j, neighborsAt A x j i ∧ loadAt p ⟨near A x j,i⟩ ≤ loadAt p ⟨x,i⟩ ∧
      (shadow A x j r ∨ ¬neighborsAt A x j r ∨ (A.F (A.h (near A x j) r)).dying.self = true ∨
        loadAt p ⟨x,r⟩ = 0) := by
  rcases h.now with ⟨j,_,f,_⟩|⟨⟨j,q,m⟩,dim⟩
  swap
  · have y := h.pair k l e j
    refine ⟨j,y.1,y.2,or_iff_not_imp_left.mpr fun s => or_iff_not_imp_left.mpr fun w => ?_⟩
    by_cases low : loadAt p ⟨x,r⟩ = 0
    · exact .inr low
    left
    have seen := contactSite (A := A) (visiblePair g p (not_not.mp w) s).1
    have on : ((p.input (Fields.nearby (A := A) x r)).side j).dying.self = true :=
      Bool.eq_true_of_not_eq_false (fun off => dim ⟨⟨j,q,m,off⟩,.inl (Nat.pos_of_ne_zero low)⟩)
    change (p.repair ((Fields.nearby (A := A) x r).side j)).toActor.dying.self = true at on
    rwa [seen,p.actor] at on
  have y := h.pair k l e j
  exact ⟨j,y.1,y.2,or_iff_not_imp_left.mpr (fun s => .inl (fun w => f (visiblePair g p w s)))⟩

end
end Gacs.Paper.Gap15
