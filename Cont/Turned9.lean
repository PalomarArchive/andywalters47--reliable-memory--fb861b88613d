module

public import Cont.Turned6
public import Cont.Turned8

/-! **The march of a member of the row on a real stage**: the clauses `Walk.walk` and `Knit.pair` of `Mine.Turned8`.

`tLead`: position i is nearer to the centre than position i+1. `Row.pair`: two members of the row with layered ages are
siblings. `Row.walk`: a member below the last ages keeps its age or goes one up, and then on a read of one of the last H dates
which showed each member beside it, if layered, in the place which allows the march, and did not show an arm cell at the last
age outside a member of age 0. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section cells
variable {s : Level} {x y : Thirteen.Cell s} {D : Bool} {k l : ℤ}

/-- Siblings away from the last age are on the same side of the cut. -/
theorem common_low {dir : Bool} (h : siblings x y dir) (hx : x.age.val+1 < s.U) (hy : y.age.val+1 < s.U) : common x y := by
  rcases (link_facts x y dir h).1 with c|c
  · exact c
  · exfalso
    rcases c with ⟨_,c⟩|⟨_,c⟩ <;> unfold cutPair at c <;> omega

/-- Two members at neighbouring addresses with layered ages are siblings. -/
theorem lay_link (mx : x.kind = .member) (my : y.kind = .member) (ax : x.addr.val = k) (ay : y.addr.val = k+sign D)
    (l1 : |k-(s.Q:ℤ)/2| < |k+sign D-(s.Q:ℤ)/2| → y.age.val ≤ x.age.val ∧ x.age.val ≤ y.age.val+1)
    (l2 : ¬|k-(s.Q:ℤ)/2| < |k+sign D-(s.Q:ℤ)/2| → x.age.val ≤ y.age.val ∧ y.age.val ≤ x.age.val+1)
    (color : x.color = y.color) : siblings x y D := by
  have lx : x.kind.live := by rw [mx]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have ly : y.kind.live := by rw [my]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have com : common x y := by
    by_cases h : ahead x y
    · refine .inl ⟨h,?_⟩
      unfold Thirteen.ahead centerDist center at h
      rw [ax,ay] at h
      exact l1 h
    · have h' := h
      unfold Thirteen.ahead centerDist center at h'
      rw [ax,ay] at h'
      refine .inr ⟨?_,l2 h'⟩
      unfold Thirteen.ahead centerDist center
      rw [ax,ay]
      have c1 := abs_cases (k-(s.Q:ℤ)/2)
      have c2 := abs_cases (k+sign D-(s.Q:ℤ)/2)
      cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at c2 h' ⊢ <;> omega
  exact ⟨lx,ly,.inl ⟨com,by rw [ax,ay],⟨fun c => Kind.noConfusion (mx.symm.trans c),
    fun c => Kind.noConfusion (my.symm.trans c)⟩,⟨fun _ c => Kind.noConfusion (my.symm.trans c),
      fun h => (member_off_arm (mx ▸ h)).elim⟩,
    fun _ c => Kind.noConfusion (mx.symm.trans c),fun h => (member_off_arm (my ▸ h)).elim⟩,color,fun c => Kind.noConfusion (mx.symm.trans c)⟩

/-- The ages of a cell which may go one up beside a sibling on the same side of the cut. -/
theorem plus_lay (ax : x.addr.val = k) (ay : y.addr.val = l) (low : x.age.val < s.U-1) (h : common (plus x) y) :
    (|k-(s.Q:ℤ)/2| < |l-(s.Q:ℤ)/2| → y.age.val ≤ x.age.val+1 ∧ x.age.val ≤ y.age.val) ∧
      (|l-(s.Q:ℤ)/2| < |k-(s.Q:ℤ)/2| → x.age.val+1 ≤ y.age.val ∧ y.age.val ≤ x.age.val+2) := by
  have pa := (plus_age low).1
  have pc : centerDist (plus x) = centerDist x := rfl
  simp only [Thirteen.common,Thirteen.ahead,Thirteen.layer,pc,pa] at h
  unfold centerDist center at h
  rw [ax,ay] at h
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact ⟨fun _ => ⟨by omega,by omega⟩,fun r => (lt_asymm a r).elim⟩
  · exact ⟨fun r => (lt_asymm a r).elim,fun _ => ⟨by omega,by omega⟩⟩

/-- The same for a sibling, below the last ages. -/
theorem plus_side {dir : Bool} (ax : x.addr.val = k) (ay : y.addr.val = l) (low : x.age.val+3 ≤ s.U)
    (near : y.age.val ≤ x.age.val+1) (h : siblings (plus x) y dir) :
    (|k-(s.Q:ℤ)/2| < |l-(s.Q:ℤ)/2| → y.age.val ≤ x.age.val+1 ∧ x.age.val ≤ y.age.val) ∧
      (|l-(s.Q:ℤ)/2| < |k-(s.Q:ℤ)/2| → x.age.val+1 ≤ y.age.val ∧ y.age.val ≤ x.age.val+2) := by
  have lowx : x.age.val < s.U-1 := by omega
  have pa := (plus_age lowx).1
  exact plus_lay ax ay lowx (common_low h (by omega) (by omega))

end cells

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i : ℕ} {t u w : Time} {D : Bool}

/-- Position i is nearer to the centre of the row than position i+1. -/
def tLead (j : Stage p d) (D : Bool) (i : ℕ) : Prop :=
  |spot j D i-(j.s.Q:ℤ)/2| < |spot j D i+sign D-(j.s.Q:ℤ)/2|

/-- Of two neighbouring positions one is nearer to the centre. -/
theorem lead_other (h : ¬tLead j D i) : |spot j D i+sign D-(j.s.Q:ℤ)/2| < |spot j D i-(j.s.Q:ℤ)/2| := by
  unfold tLead at h
  have c1 := abs_cases (spot j D i-(j.s.Q:ℤ)/2)
  have c2 := abs_cases (spot j D i+sign D-(j.s.Q:ℤ)/2)
  cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at c2 h ⊢ <;> omega

namespace Row
variable (R : Row j z a N D) (V : Sight j z a N D)
include R

/-- **Two members of the row with layered ages are siblings.** -/
theorem pair (iQ : i+1 < j.s.Q) (x : tMem j z a N D i n) (y : tMem j z a N D (i+1) n)
    (L : Lay (tLead j D) (tAge j z a D) i n) : tSib j z a D i n :=
  lay_link x.2.2.1 y.2.2.1 x.2.2.2 (y.2.2.2.trans (spot_next j D i)) L.1 L.2 (R.hue i n iQ x.2.1 x.2.2.live y.2.2.live).1

include V

/-- **March of a member.** -/
theorem walk (late : highN j.s ≤ n) (nN : n+1 ≤ N) (x : tMem j z a N D i n) (y : tMem j z a N D i (n+1))
    (low : tAge j z a D i n+3 ≤ j.s.U) :
    tAge j z a D i (n+1) = tAge j z a D i n ∨ (tAge j z a D i (n+1) = tAge j z a D i n+1 ∧
      ∃ q, q ≤ n ∧ n < q+highN j.s ∧ tMem j z a N D i q ∧ tAge j z a D i q = tAge j z a D i n ∧
      (i+1 < j.s.Q → tMem j z a N D (i+1) q → Lay (tLead j D) (tAge j z a D) i q →
        (tLead j D i → tAge j z a D i q ≤ tAge j z a D (i+1) q) ∧
          (¬tLead j D i → tAge j z a D i q+1 ≤ tAge j z a D (i+1) q)) ∧
      (i+1 < j.s.Q → tArm j z a N D (i+1) q → tAge j z a D i q = 0 → tAge j z a D (i+1) q+1 = j.s.U → False) ∧
      (∀ k, k+1 = i → tMem j z a N D k q → Lay (tLead j D) (tAge j z a D) k q →
        (tLead j D k → tAge j z a D i q+1 ≤ tAge j z a D k q) ∧ (¬tLead j D k → tAge j z a D i q ≤ tAge j z a D k q))) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  by_cases ch : j.A.h (pt j z (spot j D i)) (date a (n+1)) = j.A.h (pt j z (spot j D i)) (date a n)
  · left
    unfold tAge cellAt atCell
    rw [ch]
  obtain ⟨u,r,same⟩ := R.watched.follows k0 kQ nN ch y.2.2.live
  obtain ⟨q,qn,nq,st⟩ := read_date r late
  have xu : claim j z (spot j D i) u := (claim_congr same).mpr x.2.2
  have xq : tMem j z a N D i q := ⟨x.1,by omega,(claim_congr (st _)).mp xu⟩
  have aq : tAge j z a D i q = tAge j z a D i n := by
    unfold tAge cellAt atCell
    rw [← st,same]
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have g : (j.readControl (pt j z (spot j D i)) u).center.2.kind = .member := xu.1
  have hc : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i q := cell_same st
  have U := (Twelve.stages j.s).2
  have cq : (cellAt j z a D i q).age.val = tAge j z a D i n := aq
  have lq : (cellAt j z a D i q).age.val+3 ≤ j.s.U := by rw [cq]; exact low
  have lowc : (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val < j.s.U-1 := by rw [hc]; omega
  have lowq : (cellAt j z a D i q).age.val < j.s.U-1 := by omega
  rcases plain_march f g y.2.2.1 lowc (by rw [hc]; exact V.cold i q xq) with ⟨_,M,ag,_⟩|⟨_,ag,_⟩
  swap
  · left
    have new : tAge j z a D i (n+1) = (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val := ag
    rw [hc,cq] at new
    exact new
  right
  have new : tAge j z a D i (n+1) = (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val+1 := ag
  rw [hc,cq] at new
  refine ⟨new,q,qn,nq,xq,aq,fun iq yq L => ?_,fun iq yq z0 old => ?_,fun k e yq L => ?_⟩
  · have link := R.pair iq xq yq L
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
      have a1 : tAge j z a D (i+1) q ≤ tAge j z a D i q+1 := by
        by_cases ld : tLead j D i
        · have := (L.1 ld).1; omega
        · have := (L.2 ld).2; omega
      have a1' : (cellAt j z a D (i+1) q).age.val ≤ (cellAt j z a D i q).age.val+1 := a1
      have P := plus_side xq.2.2.2 (yq.2.2.2.trans (spot_next j D i)) lq a1' h
      exact ⟨fun ld => (P.1 ld).2,fun ld => (P.2 (lead_other ld)).1⟩
    · rw [side'] at h
      exact (h.2.2.1 yq.2.2.1).elim
  · have link := R.seam iq xq yq z0 old
    have pc : j.contact (pt j z (spot j D i)) D u := by
      change siblings (atCell j.A ⟨pt j z (spot j D i),u⟩) (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D i)) D,u⟩) D
      rw [near_mate,spot_mate,cell_same st,cell_same st]
      exact link
    obtain ⟨adj,side⟩ := sees pc (fun h => (V.clear i q iq (by omega)).1 ((shadow_same st).mp h))
    have side' : (cells (j.readControl (pt j z (spot j D i)) u)).side D = cellAt j z a D (i+1) q := by
      rw [side,near_mate,spot_mate]
      exact cell_same st
    have c0 : (cellAt j z a D i q).age.val = 0 := z0
    rcases M.2.2 D adj (by rw [side',hc]; exact link) with h|h
    · rw [side',hc] at h
      obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iq
      rw [spot_next] at l0 lQ
      have S : Seam (plus (cellAt j z a D i q)) (cellAt j z a D (i+1) q) D D (spot j D i) :=
        ⟨xq.2.2.1,yq.2.2.1,xq.2.2.2,yq.2.2.2.1.trans (by rw [spot_next]),k0,kQ,l0,lQ⟩
      have := (S.ages h).1
      have up := (plus_age lowq).1
      omega
    · exact (end_iff xu k0 kQ).mp h.2.1 (spot_inner iq)
  · subst e
    have link := Thirteen.swap _ _ D (R.pair x.1 yq xq L)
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
      have a1 : tAge j z a D k q ≤ tAge j z a D (k+1) q+1 := by
        by_cases ld : tLead j D k
        · have := (L.1 ld).2; omega
        · have := (L.2 ld).1; omega
      have a1' : (cellAt j z a D k q).age.val ≤ (cellAt j z a D (k+1) q).age.val+1 := a1
      have P := plus_side (xq.2.2.2.trans (spot_next j D k)) yq.2.2.2 lq a1' h
      exact ⟨fun ld => (P.2 ld).1,fun ld => (P.1 (lead_other ld)).2⟩
    · rw [side'] at h
      exact (h.2.2.1 yq.2.2.1).elim

end Row
end
end Gacs.Paper.SteadyBirth
