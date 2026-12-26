module

public import Loss21.Body
public import Fork21.Cluster
public import Fork21.Forward

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Damage
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New}


theorem Cluster.pre (cluster : Cluster j o c v X h) (endAt : t ≤ v)
    (fee : t+20*j.s.high ≤ h) : Preclear j o c t := by
  intro y on q lo hi bad
  have reach : c < q+8*j.s.high := lo.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have near := (cluster.close ⟨on,reach,hi.trans (add_le_add_left endAt _),bad⟩).2.2
  have pos := positive j.s
  rify at near pos fee hi
  linarith only [near,pos,fee,hi]

theorem Cluster.columns (cluster : Cluster j o c v X h)
    (date : l+2*j.s.high = z) (cz : c ≤ z) : FarColumns j o X l v := by
  intro i on far y side q lo hi
  have near : |y-Splice.pitch j o i| ≤ 12*(j.s.B:ℤ) := by omega
  refine cluster.far_safe on far near ?_ hi
  have pos := positive j.s
  rify at lo date cz pos ⊢
  linarith only [lo,date,cz,pos]

theorem Cluster.dry (cluster : Cluster j o c v X h) :
    j.clearBand o (h+40*j.s.high) v := by
  intro y on q lo hi bad
  have pos := positive j.s
  have base : c ≤ h+8*j.s.high := by
    rcases cluster.anchor with eq|hit
    · rw [eq];exact le_self_add
    exact hit.2.1.le
  have reach : c < q+8*j.s.high := by
    rify at pos base lo ⊢
    linarith only [pos,base,lo]
  have near := (cluster.close ⟨on,reach,hi,bad⟩).2.1
  rify at near pos lo
  linarith only [near,pos,lo]

theorem half_end (gap : GapDates j o r v) : r+halfRead j.s ≤ v := by
  have up := gap.finish
  rw [two_halves,←add_assoc] at up
  exact le_self_add.trans up

/-- The first date at which the missing-cohort conclusion applies
on the left lies strictly before the hit in the right strip. -/
theorem Cluster.struck (cluster : Cluster j o c v X h)
    (init : j.startBirth) (last : LastStamp j o c v) (cr : c ≤ r)
    (gap : GapDates j o r v) (late : r+halfRead j.s+29*j.s.high < h) :
    RetirementHit j o c r v := by
  have right := half_end gap
  have hit : Hit j o c v X h := by
    rcases cluster.anchor with eq|hit
    · exact ((cr.trans (le_self_add.trans le_self_add)).not_gt (late.trans_eq eq)).elim
    exact hit
  have fee : r+halfRead j.s+20*j.s.high ≤ h :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late.le
  have safe := cluster.pre right fee
  have clear : HalfClean j o r r := by
    refine ⟨.inl rfl,?_⟩
    intro y on q lo hi
    exact safe y on q ((cr.trans le_self_add).trans_lt (lo.trans_le (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)))
      (hi.trans (add_le_add_left tsub_le_self _))
  let t := r+60000000*j.s.high
  have inside : InteriorDate j.s r t := by
    refine ⟨le_rfl,?_⟩
    exact (add_le_add_left le_self_add _).trans (interior_long j r).le
  have tr := le_self_add.trans inside.2
  have dry : Preclear j o c t :=
    fun y on q lo hi => safe y on q lo (hi.trans (add_le_add_left tr _))
  obtain ⟨l,u,high,ut⟩ := dry.retire last (cluster.old_enough init last)
    (cr.trans le_self_add) (tr.trans right) (gap.missing clear t inside)
  have ur := ut.trans tr
  exact ⟨l,u,high,ur,X,h,hit.1,(ur.trans le_self_add).trans_lt late,hit.2.2⟩

/-- Start from the cohort at c or the one forty H before the hit.
If neither is available, the earlier unanimous high already suffices. -/
theorem Cluster.choose (cluster : Cluster j o c v X h)
    (init : j.startBirth) (last : LastStamp j o c v) (cr : c ≤ r)
    (gap : GapDates j o r v) (early : h ≤ r+halfRead j.s+29*j.s.high) :
    RetirementHit j o c r v ∨
    ∃ z, c ≤ z ∧ z ≤ r+halfRead j.s ∧ z ≤ h+40*j.s.high ∧
      h+40*j.s.high ≤ z+80*j.s.high ∧ Nineteen.cohort j.r j.h o z := by
  have pos := positive j.s
  rcases le_or_gt h (c+40*j.s.high) with close|far
  · refine .inr ⟨c,le_rfl,cr.trans le_self_add,?_,?_,last.stamp.1.2.2⟩
    · rcases cluster.anchor with eq|hit
      · rw [eq];exact le_self_add
      exact hit.2.1.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    rify at close ⊢
    linarith only [close]
  obtain ⟨z,eq⟩ := exists_add_of_le (le_add_self.trans far.le)
  rw [add_comm] at eq
  have cz : c < z := lt_of_add_lt_add_right (far.trans_eq eq)
  have zr : z ≤ r+halfRead j.s := by
    rify at early eq pos ⊢
    linarith only [early,eq,pos]
  have zh : z < h := (lt_add_of_pos_right _ (show 0 < 40*j.s.high by positivity)).trans_eq eq.symm
  by_cases yes : Nineteen.cohort j.r j.h o z
  · refine .inr ⟨z,cz.le,zr,zh.le.trans le_self_add,?_,yes⟩
    rw [eq]; exact le_of_eq (by ring)
  have hit : Hit j o c v X h := by
    rcases cluster.anchor with no|hit
    · exact ((cz.trans zh).ne no.symm).elim
    exact hit
  have endAt := zr.trans (half_end gap)
  have fee : z+20*j.s.high ≤ h := by
    rw [eq];exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨l,u,high,uz⟩ := (cluster.pre endAt fee).retire last
    (cluster.old_enough init last) cz.le endAt yes
  exact .inl ⟨l,u,high,uz.trans zr,X,h,hit.1,uz.trans_lt zh,hit.2.2⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Damage
