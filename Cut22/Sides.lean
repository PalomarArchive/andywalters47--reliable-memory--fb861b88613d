module

public import Cut22.Grid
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

/-! What one call of a claim sees on its two sides, in terms of the row of claims. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w u' w' : ℕ} {t v : Time} {dir : Bool}

/-- Two claims at neighboring pitches in contact. -/
def stamp (j : Stage p d) (z : ℤ) (a n : ℕ) (k : ℤ) : Prop := markAt j.fields (pt j z k) (date a n) = true
def ear (j : Stage p d) (z : ℤ) (a n : ℕ) (k : ℤ) := heard j.fields (pt j z k) (date a n)

namespace Window
variable {anchor : ℤ} (W : Window j z a N anchor)
include W

theorem meets (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n)) (i : Contested.inner j k dir)
    (hit : j.contact (pt j z k) dir (date a n)) : touch j z a n (edge k dir) := by
  have m := W.pure k dir _ (by rw [abs_le]; omega) (date_le.mpr (Nat.zero_le _)) (date_le.mpr nN) c
    (fun e => (end_iff c k0 kQ).mp e i) hit
  have M := j.open_match c.1 m hit
  have there : claim j z (mate k dir) (date a n) := by
    rw [near_mate] at m M
    refine ⟨m,M.next.trans ?_⟩
    rw [c.2]
    cases dir <;> simp only [sign,mate,Bool.false_eq_true,ite_false,ite_true]; ring
  cases dir
  · change touch j z a n (k-1)
    refine ⟨there,by rwa [show k-1+1 = k by ring],?_⟩
    have := opposite_contact (j := j) (x := pt j z k) (dir := false) (t := date a n) |>.mpr hit
    rwa [near_left] at this
  · exact ⟨c,there,hit⟩

/-- A side which is not exposed is linked. -/
theorem linked (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n)) (i : Contested.inner j k dir)
    (h : ¬anyExposed (ear j z a n k)) : touch j z a n (edge k dir) :=
  W.meets (by omega) k0 kQ nN c i (heardSibling (f := j.fields) c.1 (fun e => (end_iff c k0 kQ).mp e i) h)

/-- At a clean read both inner sides are linked and no partner carries more. -/
theorem settled (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n)) (i : Contested.inner j k dir)
    (h : ¬anyExposed (ear j z a n k)) (g : ¬Fourteen.higher (ear j z a n k)) :
    touch j z a n (edge k dir) ∧ load j z a n (mate k dir) ≤ load j z a n k := by
  have := clean_side (f := j.fields) (dir := dir) c.1 (fun e => (end_iff c k0 kQ).mp e i) h g
  refine ⟨W.linked (by omega) k0 kQ nN c i h,?_⟩
  have := this.2
  rwa [near_mate] at this

/-- A linked side protects from the Die timer. -/
theorem backed (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (h : touch j z a n (edge k dir)) :
    supportsAt (Control.cells (j.readControl (pt j z k) (date a n))) dir := by
  have both : claim j z k (date a n) ∧ claim j z (mate k dir) (date a n) ∧ j.contact (pt j z k) dir (date a n) := by
    cases dir
    · obtain ⟨l,r,s⟩ := h
      change claim j z (k-1) _ at l
      change claim j z (k-1+1) _ at r
      change j.contact (pt j z (k-1)) true _ at s
      rw [show k-1+1 = k by ring] at r
      refine ⟨r,l,?_⟩
      have := opposite_contact (j := j) (x := pt j z (k-1)) (dir := true) (t := date a n) |>.mpr s
      rwa [near_right,show k-1+1 = k by ring] at this
    · exact h
  obtain ⟨c,e,s⟩ := both
  have peer : member j.A (Gap15.near j.A (pt j z k) dir) (date a n) := by rw [near_mate]; exact e.1
  obtain ⟨adj,site⟩ := j.contact_on s.2.2.2.1 c.1 peer
    (W.guards (by omega) (by omega) (by omega) (date_le.mpr (Nat.zero_le _)) (date_le.mpr nN))
  refine ⟨⟨adj,?_⟩,fun _ => ?_⟩
  · change siblings (Control.cells (j.readControl (pt j z k) (date a n))).center
      ((j.readControl (pt j z k) (date a n)).side dir).2.repair.toActor.toCell dir
    rw [site]
    exact s
  · change ((j.readControl (pt j z k) (date a n)).side dir).2.kind = .member
    rw [site]
    exact peer

/-- A claim is lost only after an open read. -/
theorem dead (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (wN : w ≤ N) (c : Call j z a k u w) (on : claim j z k (date a u))
    (off : ¬claim j z k (date a w)) : ∃ dir, Contested.inner j k dir ∧ ¬touch j z a u (edge k dir) := by
  have uw := c.lt
  have gone : ¬member j.A (pt j z k) (date a w) := by
    intro h
    have held := c.spread.2.2.1
    have run := W.run (by omega) (k := k) (m := u) (n := w) (by omega) (by omega) uw.le wN (fun i l e => by
      rcases Nat.lt_or_ge i w with q|q
      · unfold member; rw [held i l q]; exact on.1
      · rwa [show i = w by omega])
    exact off ⟨h,by rw [j.stored W.fund run (date_le.mpr uw.le) le_rfl]; exact on.2⟩
  rcases departure (j.physical (atTime j.h (date a u)) (pt j z k) _ c.made) on.1 gone with ⟨e,doom⟩|⟨_,_,why⟩
  · have mid : k = center j.s := by
      have at' := e.near on.1 doom
      have site : Control.midway j.s k := by rw [←on.2]; exact at'
      have core := W.core
      unfold Control.midway at site
      omega
    subst mid
    have short : date a w ≤ date a u+j.s.high := by
      have := c.spread.2.1
      change date a w ≤ date a u+((highN j.s:ℕ):Time)
      unfold date
      exact_mod_cast (by omega : a+w ≤ a+u+highN j.s)
    exact (W.early _ _ (date_le.mpr (Nat.zero_le _)) (date_le.mpr wN) (date_lt.mpr uw) short c.made ⟨on,e,doom⟩).elim
  let i := j.readControl (pt j z k) (date a u)
  have mem : i.center.2.kind = .member := on.1
  obtain ⟨dir,x,y⟩ := charged_open i mem ((member_charged i mem).mpr why)
  exact ⟨dir,by_contra fun q => y ((end_iff on k0 kQ).mpr q),fun q => x (W.backed (by omega) k0 kQ (by omega) q)⟩

end Window
end
end Gacs.Paper.Contested
