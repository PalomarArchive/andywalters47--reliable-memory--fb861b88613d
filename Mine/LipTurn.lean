module

public import Mine.EarlyRim
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. The last step of an outer column in a given direction: after it the column only moves the other
way or stands still. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {l r m : ℕ} {a u b s t X E T : Time} {k : Bool}

namespace Frame

/-- The last step in the direction k before t, if there is one after X. -/
structure LastStep (j : Stage p d) (y : ℤ) (m : ℕ) (X t : Time) (k : Bool) (u z : Time) : Prop where
  call : Call j (baseAt j.A y m) u z
  after : X < z
  le : z ≤ t
  step : ∀ w, X ≤ w → u ≤ w → w < z →
    signed k (axis (plate j y z m)) = signed k (axis (plate j y w m))+2
  rest : ∀ s ∈ Set.Icc z t, signed k (axis (plate j y t m)) ≤ signed k (axis (plate j y s m))

theorem last_step (f : Frame j y l r a X E T) (on : onRim l r m) (k : Bool) (Xt : X ≤ t) (tT : t ≤ T) :
    (∀ s ∈ Set.Icc X t, signed k (axis (plate j y t m)) ≤ signed k (axis (plate j y s m))) ∨
      ∃ u z, LastStep j y m X t k u z := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  let F (t : Time) := {b | b ≤ t ∧ switch j.h (baseAt j.A y m) b} ∩ Set.Ioi X
  have fin (t : Time) : (F t).Finite := (reg.finite _ t).subset Set.inter_subset_left
  suffices main : ∀ n t, X ≤ t → t ≤ T → (F t).ncard ≤ n →
      (∀ s ∈ Set.Icc X t, signed k (axis (plate j y t m)) ≤ signed k (axis (plate j y s m))) ∨
        ∃ u z, LastStep j y m X t k u z from main _ t Xt tT le_rfl
  have same {v w : Time} (h : j.h (baseAt j.A y m) v = j.h (baseAt j.A y m) w) :
      plate j y v m = plate j y w m := by
    change (j.data _ v).repair.toCell = (j.data _ w).repair.toCell
    unfold data; rw [h]
  intro n
  induction n with
  | zero =>
    intro t Xt tT none
    left
    intro s hs
    have empty : F t = ∅ := (Set.ncard_eq_zero (fin t)).mp (by omega)
    suffices h : j.h (baseAt j.A y m) t = j.h (baseAt j.A y m) s by rw [same h]
    by_contra no
    obtain ⟨b,sb,bt,sw⟩ := change_between reg.right hs.2 no
    have : b ∈ F t := ⟨⟨bt,sw⟩,hs.1.trans_lt sb⟩
    rw [empty] at this
    exact this
  | succ n ih =>
    intro t Xt tT few
    obtain ⟨b,bt,sw,eq,top⟩ := latest reg.right reg.finite (baseAt j.A y m) t
    have still (s : Time) (bs : b ≤ s) (st : s ≤ t) : plate j y t m = plate j y s m := by
      apply same
      by_contra no
      obtain ⟨z,sz,zt,q⟩ := change_between reg.right st no
      exact (bs.trans_lt sz).not_ge (top z zt q)
    rcases le_or_gt b X with early|Xb
    · exact .inl fun s hs => by rw [still s (early.trans hs.1) hs.2]
    have bT := bt.trans tT
    obtain ⟨u,c,_⟩ := switch_call (f.rim m on) (f.startX.trans_lt Xb) bT sw
    have wX : X ≤ max X u := le_max_left _ _
    have wu : u ≤ max X u := le_max_right _ _
    have wb : max X u < b := max_lt Xb c.lt
    have hold (w : Time) (uw : u ≤ w) (wb : w < b) : plate j y w m = plate j y (max X u) m :=
      same ((c.still w uw wb).trans (c.still _ wu (max_lt Xb c.lt)).symm)
    have move := f.axis_move on c Xb bT wX wu wb
    by_cases up : signed k (axis (plate j y b m)) = signed k (axis (plate j y (max X u) m))+2
    · right
      refine ⟨u,b,c,Xb,bt,fun w _ uw wb' => ?_,fun s hs => by rw [still s hs.1 hs.2]⟩
      rw [hold w uw wb']; exact up
    have low : signed k (axis (plate j y b m)) ≤ signed k (axis (plate j y (max X u) m)) := by
      cases k <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true] at up ⊢ <;> omega
    have less : (F (max X u)).ncard ≤ n := by
      have sub : F (max X u) ⊂ F t := by
        refine ⟨fun z hz => ⟨⟨hz.1.1.trans (wb.le.trans bt),hz.1.2⟩,hz.2⟩,fun back => ?_⟩
        exact (back (show b ∈ F t from ⟨⟨bt,sw⟩,Xb⟩)).1.1.not_gt wb
      have := Set.ncard_lt_ncard sub (fin t)
      omega
    have tail (s : Time) (hs : s ∈ Set.Icc (max X u) t) :
        signed k (axis (plate j y t m)) ≤ signed k (axis (plate j y s m)) := by
      rw [still b le_rfl bt]
      rcases le_or_gt b s with bs|sb
      · rw [←still b le_rfl bt,still s bs hs.2]
      rw [hold s (wu.trans hs.1) sb]; exact low
    rcases ih (max X u) wX (wb.le.trans bT) less with h|⟨v,z,h⟩
    · left
      intro s hs
      rcases le_total s (max X u) with e|e
      · exact (tail _ ⟨le_rfl,wb.le.trans bt⟩).trans (h s ⟨hs.1,e⟩)
      exact tail s ⟨e,hs.2⟩
    right
    refine ⟨v,z,h.call,h.after,h.le.trans (wb.le.trans bt),h.step,fun s hs => ?_⟩
    rcases le_total s (max X u) with e|e
    · exact (tail _ ⟨le_rfl,wb.le.trans bt⟩).trans (h.rest s ⟨hs.1,e⟩)
    exact tail s ⟨e,hs.2⟩
end Frame
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Frame.last_step
