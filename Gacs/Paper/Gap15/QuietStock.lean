module

public import Gacs.Paper.Gap15.Quiet

/-! G → F. The same precursor through the clean collar on the far side of the island. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {o : ℤ}

/-- A high nonmember still in the protected column after damage
was already there, with the very same residue, at the earlier cut. -/
theorem quiet_back (f : Gap15.funded j.s)
    (q : Quiet j.s j.L j.h x a t) (ready : 2*j.s.high ≤ a)
    (span : t ≤ a+reachSpan j.s)
    (stock : Mature (atCell j.A ⟨x,t⟩) (15000000*j.s.Q))
    (base : Twelve.colony x (atCell j.A ⟨x,t⟩).toHead = o)
    (past : a+j.s.high < v) (l : v ≤ t) :
    ∃ m ≤ 30000000*j.s.Q, Mature (atCell j.A ⟨x,v⟩) m ∧
      Twelve.colony x (atCell j.A ⟨x,v⟩).toHead = o := by
  have c := j.quiet_column q ready
  have law := (j.protocol f).table
  have limit : 15000000*j.s.Q ≤ Gap15.lossJ j.s := (old_delay (n:=0) (by simp : 25*0 ≤ j.s.Q)).2
  have stays := c.old_unbroken law j.orders span stock limit
  have idx := c.preserved law stays past l le_rfl
    (show presentResidue j.A x t (index (atCell j.A ⟨x,t⟩).toHead) from ⟨stock.live,rfl⟩)
  have see := j.quiet_see q ready (le_self_add.trans past.le) l
  obtain ⟨h⟩ := c.lifetime (z':=⟨x,t⟩) l
    (fun w k => c.old_live stays (past.trans_le k.1) k.2 law stock.live) past le_rfl see span
  refine ⟨_,?_,h.older_role law stock,?_⟩
  · have : h.n ≤ 15000000*j.s.Q := h.charges; omega
  unfold Twelve.colony
  rw [idx.2]
  exact base

/-- A prior absence excludes all of these precursors. Only a
312-pitch approach is needed before the possible interruption. -/
theorem quiet_old {c : Time} (f : Gap15.funded j.s)
    (q : Quiet j.s j.L j.h x a t) (ready : 2*j.s.high ≤ a)
    (span : t ≤ a+reachSpan j.s) (limit : c ≤ a+reachSpan j.s)
    (pre : ∀ z, 25*|z-Nineteen.place j.s o i| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h z a c)
    (dest : i < j.s.Q) (dist : |x-Nineteen.place j.s o i| ≤ 312*(j.s.B:ℤ))
    (past : a+j.s.high < u) (wait : u+170000*j.s.high ≤ min t c)
    (prior : ¬atIndex j.r j.h o i u)
    (base : Twelve.colony x (atCell j.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell j.A ⟨x,t⟩) (15000000*j.s.Q)) : False := by
  have early := past.trans_le (le_self_add.trans wait)
  obtain ⟨m,small,prev,origin⟩ := j.quiet_back f q ready span stock base early (min_le_left t c)
  obtain ⟨n,h,dir,route⟩ := approach (q:=312) origin dest (by simpa using dist)
  have lag : oldLag j.s n ≤ 170000*j.s.high := by
    unfold oldLag
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (by omega : n*533 ≤ 170000)
  have big := reach_modulus j.s
  have phase : m+1203*n ≤ Gap15.lossJ j.s := by
    unfold Gap15.lossJ Gap15.budgetJ
    rw [show Gap15.attribUnits = 846302829 by decide]
    omega
  obtain ⟨act,base⟩ :=
    route.occupies (j.protocol f).table j.orders (realClock j) (actualPurge j)
      (fun z hz => j.quiet_column (pre z hz) ready)
      (fun z hz _ d => j.quiet_see (pre z hz) ready d.1 d.2)
      limit (show 25*n ≤ j.s.Q by omega) prev phase past ((add_le_add_right lag _).trans wait) (min_le_right _ _)
  exact prior (j.already act base)

end Stage

end
end Gacs.Paper.Frontier
