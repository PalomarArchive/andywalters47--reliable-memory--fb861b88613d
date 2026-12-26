module

public import Gacs.Paper.S14.Center

/-! The corrected end reports (#4109, #4112).
Use the same two G-edge fields, filled in parallel.
Use the center assignment in a specified part of the
computation, keeping its triggering age explicit. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (u : Input (Sprout s))

def relayDir (choose : Prop) :=
  if u.center.addr.val = center s then
    if choose then shorter u.center.ends else u.center.dir
  else (u.side (decide (u.center.addr.val < center s))).dir

def bothEnds (choose : Prop) : Sprout s :=
  if passing u then
    {u.center with ends := passEnd u, dir := relayDir u choose}
  else u.center

/-- For a germ during computation, each indicated
end report now uses the corresponding body of 14.12.
The left assignment agrees with the original cfor
including at an external boundary. -/
theorem both_ends (c : Prop) (h : passing u) :
    (bothEnds u c).ends = passEnd u ∧
    (bothEnds u c).ends false = (passGermSize u).ends false ∧
    (bothEnds u c).ends true = (sizeBody u true).ends true := by
  simp [bothEnds,h,passGermSize,sizeBody]

/-- Away from the center, a direction is relayed
from the inward neighbor in the rule's indicated arm.
The same side supplies the dominant bit. -/
theorem relays (c : Prop) (h : passing u) (j : Bool)
    (k : outward u.center.toCell j) (b : Bool) :
    (bothEnds u c).dir = (u.side (!j)).dir ∧
    passDominant u b = (u.side (!j)).dominant := by
  refine ⟨?_,pass_bit u j h.1 k b⟩
  cases j
  · change u.center.addr.val < center s at k
    simp [bothEnds,relayDir,h,ne_of_lt k,k]
  · change center s < u.center.addr.val at k
    simp [bothEnds,relayDir,h,ne_of_gt k,not_lt_of_ge k.le]

/-- The central assignment reads both old endpoint
reports once it is called. -/
theorem central_dir (c : Prop) (h : passing u) (k : u.center.addr.val = center s)
    (choose : c) : (bothEnds u c).dir = shorter u.center.ends := by
  simp [bothEnds,h,relayDir,k,choose]

variable (e : Ends s)

/-- The size used in counting the cells can be
computed from the local end reports. Only the
ordered, center-covering case is promised exact. -/
def report : GSize s :=
  if h : 0 < population e ∧ population e ≤ 5*s.Q then
    ⟨(population e).toNat,by omega⟩
  else ⟨0,by omega⟩

/-- Exact guarded size. -/
theorem reported (h : coversCenter e) :
    ((report e).val:ℤ) = population e ∧ 0 < (report e).val := by
  obtain ⟨n,l,b⟩ := (count_germ e h).2.1
  unfold report
  split <;> dsimp <;> omega

/-- The equality of ends and known center define
a linear-in-size path budget. -/
theorem shorter_than (h : coversCenter e) (i : ℤ)
    (a : i ∈ Set.Icc (e false).val (e true).val) :
    |i-center s| < (report e).val := by
  have z := (reported e h).1
  unfold population measureSize at z
  unfold coversCenter at h
  rw [Set.mem_Icc] at a
  rw [abs_lt]
  omega

end
end Gacs.Paper.Fourteen
