module

public import Gacs.Paper.S17.HalfRenewal
public import Gacs.Paper.S17.LaneSwitch
public import Gacs.Paper.S19.ClockMargin

/-! §16.4 → §20.2. An addressed member domain followed by an interior-age reading cannot remain invisible on a clear half. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace DateProof
variable {M : Ten.Rob L.S L.D} {c : Controls r}

/-- A protected addressed colony can fail its full observation
only if every pitch is within Q ages of a work-period cut. -/
theorem cut_or_visible (same : M.L = L.L) (width : M.B = s.B)
    (g : Fifteen.Ground (scene r h c M)) (q : Seventeen.addressed (scene r h c M) x t)
    (absent : ¬members r h x t) (i : ℕ) (inside : i < s.Q) :
    (stateRow r h x t i).age.val < s.Q ∨ s.U ≤ (stateRow r h x t i).age.val+s.Q := by
  unfold Seventeen.addressed at q
  rw [sameRow width] at q
  by_contra! mid
  refine absent ⟨q.1,interval_of_middle q.1 inside mid.1 mid.2,?_⟩
  intro k l
  refine ⟨?_,(q.2 k l).1⟩
  rw [←same]
  apply (g.letters _ _).1
  change (c.actor (h (Nineteen.place s x k) t)).toCell.kind.live
  rw [c.observed]
  exact q.1.1.1 k l

/-- The age test needed at the second date now has two
physical cases. A present update reads a different lower
row. Silent expiration requires a prolonged failure even
in a protected strip. The old stamp draws on an accepted packet. -/
theorem switch_cases (d : discrete h) (reg : Regular L.L.vacancy s.B h)
    (same : M.L = L.L) (width : M.B = s.B) (large : M.P.upper = s.high)
    (ground : Fifteen.Ground (scene r h c M))
    (safe : protectedReads r h) (cover : guarded r h x a false)
    (p : paired r h x a u v) :
    ∃ z, u ≤ z ∧ priorStamp r h x z v ∧
      Nineteen.storedAt r h x z ∧
      decoded r h x u = fromRow r h x z ∧
      ((candidate r h x v ∧ decoded r h x v = fromRow r h x v ∧
         fromRow r h x z ≠ fromRow r h x v) ∨
       (v = z+Nineteen.lookback s ∧ decoded r h x v = U.L.vacancy.vac ∧
         ∃ b ∈ ({z,z+halfRead s}:Set Time), secured s L h x b ∧
          ∀ t, middleRead s b t → ¬members r h x t ∧
            (Seventeen.addressed (scene r h c M) x t → ∀ i < s.Q,
              (stateRow r h x t i).age.val < s.Q ∨
                s.U ≤ (stateRow r h x t i).age.val+s.Q))) := by
  obtain ⟨z,uz,q,ready,prev,action⟩ := report d safe cover p
  refine ⟨z,uz,q,ready,prev,action.imp_right ?_⟩
  rintro ⟨exp,absent,vac⟩
  have first := (Twenty.first r h p).1
  have pos := (limits s.next).2.2.1.trans_le (limits s.next).2.2.2.1
  have early : a < z+2*s.next.high :=
    (first.trans uz).trans_lt (lt_add_of_pos_right _ (by positivity))
  have time : z+Nineteen.lookback s ≤ a+3*s.next.high :=
    exp.symm.trans_le (p.2.2.2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  rw [exp] at absent
  obtain ⟨b,k,free,failed⟩ :=
    empty_half reg same width large ground.tests cover early time absent
  exact ⟨exp,vac,b,k,free,fun t l =>
    ⟨failed _ l,fun q => cut_or_visible same width ground q (failed t l)⟩⟩

end DateProof

end
end Gacs.Paper.Frontier
