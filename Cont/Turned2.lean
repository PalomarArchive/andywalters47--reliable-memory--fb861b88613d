module

public import Cont.Turned
public import Cont.Deaths
public import Cont.RowclockB

/-! **The record of a converting row on a real stage**, second part: what a call sees of its neighbours.

`sees`: a cell reads a physical sibling one pitch away, if no bad letter lies between them. `Sight`: the two hypotheses `clear`
(no bad letter between neighbouring pitches of the row) and `cold` (a member of the row is not pinned; this one is new).

`Row.march`: the clause `march` of the record. `Row.hold`: the clause `hold`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section cells
variable {s : Level} {x y c : Thirteen.Cell s} {D dir : Bool} {k : ℤ}

/-- Of two arm cells of one arm the one with the lower pitch number from the root is nearer. -/
theorem arm_ahead (ax : x.addr.val = k+sign D*s.Q) (ay : y.addr.val = k+sign D+sign D*s.Q) (k0 : 0 ≤ k) (kQ : k < s.Q)
    (l0 : 0 ≤ k+sign D) (lQ : k+sign D < s.Q) : ahead x y := by
  have p := le_abs_self (y.addr.val-(s.Q:ℤ)/2)
  have n := neg_le_abs (y.addr.val-(s.Q:ℤ)/2)
  unfold Thirteen.ahead centerDist center
  refine abs_lt.mpr ?_
  cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at ax ay l0 lQ <;> constructor <;> omega

/-- A cell which may go one age up beside a farther sibling: the farther one has caught up. -/
theorem plus_outer (ah : ahead c y) (low : c.age.val < s.U-1) (h : siblings (plus c) y dir) : c.age.val ≤ y.age.val := by
  have pa := (plus_age low).1
  have pc : centerDist (plus c) = centerDist c := rfl
  have ah' : centerDist c < centerDist y := ah
  rcases h.2.2.1 with w|w
  · rcases w.1 with ⟨_,l⟩|⟨b,_⟩
    · have := l.2
      omega
    · exact (lt_asymm ah' (show centerDist y < centerDist c from b)).elim
  · rcases w.crossing with ⟨_,c0,_⟩|⟨b,_⟩
    · omega
    · exact (lt_asymm ah' (show centerDist y < centerDist c from b)).elim

/-- A cell which may go one age up beside a nearer sibling: the nearer one is ahead, or they straddle the cut. -/
theorem plus_inner (ah : ahead y c) (low : c.age.val < s.U-1) (h : siblings (plus c) y dir) :
    c.age.val+1 ≤ y.age.val ∨ (y.age.val = 0 ∧ c.age.val+2 = s.U) := by
  have pa := (plus_age low).1
  have ah' : centerDist y < centerDist c := ah
  rcases h.2.2.1 with w|w
  · rcases w.1 with ⟨b,_⟩|⟨_,l⟩
    · exact (lt_asymm ah' (show centerDist c < centerDist y from b)).elim
    · have := l.1
      exact .inl (by omega)
  · rcases w.crossing with ⟨b,_⟩|⟨_,y0,pU⟩
    · exact (lt_asymm ah' (show centerDist c < centerDist y from b)).elim
    · exact .inr ⟨y0,by omega⟩

end cells

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i : ℕ} {t u w : Time} {D : Bool}

/-- **A call reads a physical sibling.** With no bad letter between the two pitches the side is adjacent and shows that cell. -/
theorem sees {x : ℤ} {dir : Bool} (pair : j.contact x dir u) (clear : ¬shadow j.A x dir u) :
    (j.readControl x u).adjacent dir = true ∧
      (cells (j.readControl x u)).side dir = atCell j.A ⟨Gap15.near j.A x dir,u⟩ := by
  have raw := visiblePair j.ground j.fields pair clear
  have adj : (Gap15.Fields.nearby (A:=j.A) x u).adjacent dir = true := raw.1
  have site := Gap15.contactSite (A:=j.A) adj
  have here := (j.ground.letters _ pair.1).1
  have there := j.ground.letters _ pair.2.1
  have seen : seenLetter j.A.M.L ((Gap15.Fields.nearby (A:=j.A) x u).side dir) := by
    rw [site]; exact there
  have ad : (j.inputAt x u).adjacent dir = true := by
    change (ports j.A.M.L (Gap15.Fields.nearby (A:=j.A) x u)).adjacent dir = true
    simp only [ports]
    rw [ite_eq_left ⟨here,seen⟩]
    exact adj
  have nb := (Stage.nearby (j := j) (x := x) (t := u) (i := dir) ad).2
  refine ⟨ad,?_⟩
  change ((j.inputAt x u).side dir).2.repair.toCell = _
  rw [nb]
  rfl

theorem spot_back (j : Stage p d) (D : Bool) (i : ℕ) : mate (spot j D (i+1)) (!D) = spot j D i := by
  cases D <;> simp only [spot,mate,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

theorem spot_inner (iQ : i+1 < j.s.Q) : SteadyBirth.inner j (spot j D i) D := by
  cases D <;> simp only [spot,SteadyBirth.inner,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- No bad letter stands at a date at which none stands on the same row. -/
theorem shadow_same {x : ℤ} {dir : Bool} {q : ℕ} (st : ∀ y, j.A.h y u = j.A.h y (date a q)) :
    shadow j.A x dir u ↔ shadow j.A x dir (date a q) := by
  unfold shadow
  simp only [st]

theorem cell_same {x : ℤ} {q : ℕ} (st : ∀ y, j.A.h y u = j.A.h y (date a q)) :
    atCell j.A ⟨x,u⟩ = atCell j.A ⟨x,date a q⟩ := by
  unfold atCell
  rw [st]

/-- **What the calls of the row see.** -/
structure Sight (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop where
  /-- no bad letter between neighbouring pitches of the row -/
  clear : ∀ i n, i+1 < j.s.Q → n ≤ N → ¬shadow j.A (pt j z (spot j D i)) D (date a n) ∧
    ¬shadow j.A (pt j z (spot j D (i+1))) (!D) (date a n)
  /-- a member of the row is not pinned -/
  cold : ∀ i n, tMem j z a N D i n → (cellAt j z a D i n).frozen.val = 0

namespace Row
variable (R : Row j z a N D) (V : Sight j z a N D)
include R V

/-- **March of an arm cell.** It goes one age up, on a read of one of the last H dates at which a layered outer arm cell had
caught up and a layered inner arm cell was ahead. -/
theorem march (late : highN j.s ≤ n) (nN : n+1 ≤ N) (x : tArm j z a N D i n) (y : tArm j z a N D i (n+1))
    (ne : tAge j z a D i (n+1) ≠ tAge j z a D i n) :
    tAge j z a D i (n+1) = tAge j z a D i n+1 ∧ ∃ q, q ≤ n ∧ n < q+highN j.s ∧ tArm j z a N D i q ∧
      tAge j z a D i q = tAge j z a D i n ∧
      (i+1 < j.s.Q → tArm j z a N D (i+1) q → tAge j z a D (i+1) q ≤ tAge j z a D i q →
        tAge j z a D i q ≤ tAge j z a D (i+1) q+1 → tAge j z a D i q ≤ tAge j z a D (i+1) q) ∧
      (∀ k, k+1 = i → tArm j z a N D k q → tAge j z a D i q ≤ tAge j z a D k q →
        tAge j z a D k q ≤ tAge j z a D i q+1 → tAge j z a D i q+1 ≤ tAge j z a D k q) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  have ch : j.A.h (pt j z (spot j D i)) (date a (n+1)) ≠ j.A.h (pt j z (spot j D i)) (date a n) := fun e => ne (by
    unfold tAge cellAt atCell
    rw [e])
  obtain ⟨u,r,same⟩ := R.watched.follows k0 kQ nN ch y.2.2.live
  obtain ⟨q,qn,nq,st⟩ := read_date r late
  have xu : armAt j z D (spot j D i) u := (armAt_congr same).mpr x.2.2
  have xq : tArm j z a N D i q := ⟨x.1,by omega,(armAt_congr (st _)).mp xu⟩
  have aq : tAge j z a D i q = tAge j z a D i n := by
    unfold tAge cellAt atCell
    rw [← st,same]
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have g : (j.readControl (pt j z (spot j D i)) u).center.2.kind = .growth D := xu.1
  have out : (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2.kind ≠ .member := fun e =>
    Kind.noConfusion ((show (atCell j.A ⟨pt j z (spot j D i),date a (n+1)⟩).kind = .member from e).symm.trans y.2.2.1)
  obtain ⟨_,_,_,age⟩ := arm_motion f (growth_live g) y.2.2.live out
  have hc : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i q := cell_same st
  have new : tAge j z a D i (n+1) = (movement (j.readControl (pt j z (spot j D i)) u)).1.age.val := by rw [age]; rfl
  unfold movement at new
  rcases march_cases (cells (j.readControl (pt j z (spot j D i)) u))
    (j.readControl (pt j z (spot j D i)) u).center.2.marchWait with ⟨_,M,e⟩|⟨_,e1,_⟩
  swap
  · rw [e1,hc] at new
    exact (ne (new.trans aq)).elim
  have up := (plus_age M.2.1).1
  rw [e,up,hc] at new
  have low := M.2.1
  rw [hc] at low
  refine ⟨by rw [new]; exact congrArg (·+1) aq,q,qn,nq,xq,aq,fun iq yq lo hi => ?_,fun k e yq lo hi => ?_⟩
  · obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iq
    rw [spot_next] at l0 lQ
    have link := R.arms iq xq yq lo hi
    have pc : j.contact (pt j z (spot j D i)) D u := by
      change siblings (atCell j.A ⟨pt j z (spot j D i),u⟩) (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D i)) D,u⟩) D
      rw [near_mate,spot_mate,cell_same st,cell_same st]
      exact link
    obtain ⟨adj,side⟩ := sees pc (fun h => (V.clear i q iq (by omega)).1 ((shadow_same st).mp h))
    have side' : (cells (j.readControl (pt j z (spot j D i)) u)).side D = cellAt j z a D (i+1) q := by
      rw [side,near_mate,spot_mate]
      exact cell_same st
    rcases M.2.2 D adj (by rw [side',hc]; exact link) with h|h
    · rw [side',hc] at h
      exact plus_outer (arm_ahead xq.2.2.2.1 (yq.2.2.2.1.trans (by rw [spot_next])) k0 kQ l0 lQ) low h
    · exact Kind.noConfusion (h.1.symm.trans g)
  · subst e
    obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) yq.1
    have k0' := k0
    have kQ' := kQ
    rw [spot_next] at k0' kQ'
    have link := Thirteen.swap _ _ D (R.arms x.1 yq xq lo hi)
    have pc : j.contact (pt j z (spot j D (k+1))) (!D) u := by
      change siblings (atCell j.A ⟨pt j z (spot j D (k+1)),u⟩)
        (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D (k+1))) (!D),u⟩) (!D)
      rw [near_mate,spot_back,cell_same st,cell_same st]
      exact link
    obtain ⟨adj,side⟩ := sees pc (fun h => (V.clear k q x.1 (by omega)).2 ((shadow_same st).mp h))
    have side' : (cells (j.readControl (pt j z (spot j D (k+1))) u)).side (!D) = cellAt j z a D k q := by
      rw [side,near_mate,spot_back]
      exact cell_same st
    rcases M.2.2 (!D) adj (by rw [side',hc]; exact link) with h|h
    · rw [side',hc] at h
      have U := (Twelve.stages j.s).2
      have pi : (cellAt j z a D (k+1) q).age.val+1 ≤ (cellAt j z a D k q).age.val ∨
          ((cellAt j z a D k q).age.val = 0 ∧ (cellAt j z a D (k+1) q).age.val+2 = j.s.U) :=
        plus_inner (arm_ahead yq.2.2.2.1 (xq.2.2.2.1.trans (by rw [spot_next])) l0 lQ k0' kQ') low h
      have lo' : (cellAt j z a D (k+1) q).age.val ≤ (cellAt j z a D k q).age.val := lo
      change (cellAt j z a D (k+1) q).age.val+1 ≤ (cellAt j z a D k q).age.val
      omega
    · exact Kind.noConfusion (h.1.symm.trans g)

/-- **A member at age 0 waits for the arm cell outside it.** If it leaves age 0, its read did not show that arm cell at the
last age. -/
theorem hold (iQ : i+1 < j.s.Q) (late : highN j.s ≤ n) (nN : n+1 ≤ N) (x : tMem j z a N D i n)
    (y : tMem j z a N D i (n+1)) (z0 : tAge j z a D i n = 0) (ne : tAge j z a D i (n+1) ≠ 0) :
    ∃ q, q ≤ n ∧ n < q+highN j.s ∧ tMem j z a N D i q ∧ ¬(tArm j z a N D (i+1) q ∧ tAge j z a D (i+1) q+1 = j.s.U) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  have ch : j.A.h (pt j z (spot j D i)) (date a (n+1)) ≠ j.A.h (pt j z (spot j D i)) (date a n) := fun e => ne (by
    rw [← z0]
    unfold tAge cellAt atCell
    rw [e])
  obtain ⟨u,r,same⟩ := R.watched.follows k0 kQ nN ch y.2.2.live
  obtain ⟨q,qn,nq,st⟩ := read_date r late
  have xu : claim j z (spot j D i) u := (claim_congr same).mpr x.2.2
  have xq : tMem j z a N D i q := ⟨x.1,by omega,(claim_congr (st _)).mp xu⟩
  have aq : tAge j z a D i q = tAge j z a D i n := by
    unfold tAge cellAt atCell
    rw [← st,same]
  refine ⟨q,qn,nq,xq,fun ⟨yq,old⟩ => ?_⟩
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have g : (j.readControl (pt j z (spot j D i)) u).center.2.kind = .member := xu.1
  have hc : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i q := cell_same st
  have U := (Twelve.stages j.s).2
  have c0 : (cellAt j z a D i q).age.val = 0 := aq.trans z0
  have link := R.seam iQ xq yq (aq.trans z0) old
  have pc : j.contact (pt j z (spot j D i)) D u := by
    change siblings (atCell j.A ⟨pt j z (spot j D i),u⟩) (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D i)) D,u⟩) D
    rw [near_mate,spot_mate,cell_same st,cell_same st]
    exact link
  obtain ⟨adj,side⟩ := sees pc (fun h => (V.clear i q iQ (by omega)).1 ((shadow_same st).mp h))
  have side' : (cells (j.readControl (pt j z (spot j D i)) u)).side D = cellAt j z a D (i+1) q := by
    rw [side,near_mate,spot_mate]
    exact cell_same st
  have low : (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val < j.s.U-1 := by rw [hc,c0]; omega
  rcases plain_march f g y.2.2.1 low (by rw [hc]; exact V.cold i q xq) with ⟨_,M,_,_⟩|⟨_,ag,_⟩
  · rcases M.2.2 D adj (by rw [side',hc]; exact link) with h|h
    · rw [side',hc] at h
      obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
      rw [spot_next] at l0 lQ
      have S : Seam (plus (cellAt j z a D i q)) (cellAt j z a D (i+1) q) D D (spot j D i) :=
        ⟨xq.2.2.1,yq.2.2.1,xq.2.2.2,yq.2.2.2.1.trans (by rw [spot_next]),k0,kQ,l0,lQ⟩
      have := (S.ages h).1
      have up := (plus_age (x := cellAt j z a D i q) (by rw [c0]; omega)).1
      omega
    · exact (end_iff xu k0 kQ).mp h.2.1 (spot_inner iQ)
  · have new : tAge j z a D i (n+1) = (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val := ag
    rw [hc,c0] at new
    exact ne new

end Row
end
end Gacs.Paper.SteadyBirth
