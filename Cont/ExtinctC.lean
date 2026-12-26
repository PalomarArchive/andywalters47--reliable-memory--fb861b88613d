module

public import Cont.ExtinctA

/-! When a neighbour holds an arm cell back. For an arm cell of direction D the sibling toward the root must be one age
ahead and the sibling away from it must have caught up. The only other hold is a neighbour of another kind at the last age
while the cell has age zero. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

/-- The distance of an address from the end of the root row, counted outward in direction D. -/
def away (s : Level) (D : Bool) (r : ℤ) : ℤ := if D then r-((s.Q:ℤ)-1) else -r

theorem away_step (D dir : Bool) (r : ℤ) : away s D (r+sign dir) = away s D r+(if dir = D then 1 else -1) := by
  unfold away sign
  cases D <;> cases dir <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;> omega

/-- An arm cell is 1..Q addresses out. -/
theorem wing_away {c : Thirteen.Cell s} {D : Bool} (wc : c.kind.extension D) (lc : Twelve.legal c.toHead) :
    1 ≤ away s D c.addr.val ∧ away s D c.addr.val ≤ s.Q := by
  unfold Twelve.legal at lc
  unfold away
  rcases wc with e|e <;> rw [e] at lc <;> dsimp only at lc <;> simp only [Twelve.arm,Twelve.usual] at lc <;>
    cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at lc ⊢ <;> constructor <;> omega

/-- What stands at a given distance: an arm cell of the same direction outside, the end member at distance zero. -/
theorem kin_kind {y : Thirteen.Cell s} {D : Bool} (live : y.kind.live) (ng : y.kind ≠ .germ)
    (law : Twelve.legal y.toHead) (far : 0 ≤ away s D y.addr.val) :
    (1 ≤ away s D y.addr.val → y.kind.extension D ∧ away s D y.addr.val ≤ s.Q) ∧
      (away s D y.addr.val = 0 → y.kind = .member ∧ (y.addr.val:ℤ) = endAddr s D) := by
  unfold Twelve.legal at law
  unfold away endAddr at *
  unfold Kind.extension
  rcases live with ⟨l1,l2⟩
  rcases e : y.toHead.kind with _|_|_|b|b|_ <;> rw [e] at law
  · exact absurd e l1
  · exact absurd e l2
  · exact absurd e ng
  · have law : usual s y.addr ∧ Twelve.arm s b y.addr ∧ -(s.Q:ℤ)+1 ≤ (y.addr:ℤ) ∧ (y.addr:ℤ) ≤ 2*s.Q-2 := law
    simp only [Twelve.arm,Twelve.usual] at law
    cases D <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at law far ⊢ <;>
      first | (exfalso; omega) | exact ⟨fun _ => ⟨by simp,by omega⟩,fun h => by omega⟩
  · have law : usual s y.addr ∧ Twelve.arm s b y.addr := law
    simp only [Twelve.arm,Twelve.usual] at law
    cases D <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at law far ⊢ <;>
      first | (exfalso; omega) | exact ⟨fun _ => ⟨by simp,by omega⟩,fun h => by omega⟩
  · have law : (0:ℤ) ≤ y.addr ∧ (y.addr:ℤ) < s.Q := law
    cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at far ⊢ <;>
      exact ⟨fun h => by omega,fun h => ⟨trivial,by omega⟩⟩

/-- The distance from the centre in terms of the distance from the end. -/
theorem dist_away (q : 1 ≤ s.Q) (x : Thirteen.Cell s) (D : Bool) (h : 0 ≤ away s D x.addr.val) :
    centerDist x = away s D x.addr.val+(if D then (s.Q:ℤ)-1-(s.Q:ℤ)/2 else (s.Q:ℤ)/2) := by
  unfold centerDist center
  unfold away at h ⊢
  cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

/-- Siblings below the last age are at most one age apart. -/
theorem ages_near {c y : Thirteen.Cell s} {dir : Bool} (h : siblings c y dir) (c0 : 0 < c.age.val)
    (low : c.age.val+1 < s.U) : c.age.val ≤ y.age.val+1 ∧ y.age.val ≤ c.age.val+1 := by
  obtain ⟨_,_,w,_,_⟩ := h
  rcases w with ⟨k,_⟩|⟨_,cross,_,_⟩
  · rcases k with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
  · rcases cross with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.cutPair at l <;> omega

/-- **Nothing holds the cell** when the sibling toward the root is ahead, the sibling away from it has caught up, and no
neighbour of another kind stands at the last age while the cell has age zero. -/
theorem wing_loose {c y : Thirteen.Cell s} {D dir : Bool} (q : 1 ≤ s.Q) (h : siblings c y dir) (wc : c.kind.extension D)
    (lc : Twelve.legal c.toHead) (ly : Twelve.legal y.toHead) (low : c.age.val+1 < s.U)
    (old : c.age.val = 0 → y.kind ≠ .member → y.age.val+1 ≠ s.U)
    (outer : dir = D → y.kind.extension D → away s D y.addr.val = away s D c.addr.val+1 → c.age.val ≤ y.age.val)
    (inner : dir = (!D) → (y.kind.extension D ∨ (y.kind = .member ∧ (y.addr.val:ℤ) = endAddr s D)) →
      away s D y.addr.val = away s D c.addr.val-1 → c.age.val ≤ y.age.val → c.age.val+1 ≤ y.age.val) :
    siblings (plus c) y dir := by
  have kc := wing_away wc lc
  have ng : c.kind ≠ .germ := by rcases wc with e|e <;> rw [e] <;> exact fun h => Kind.noConfusion h
  have dc := dist_away q c D (by omega)
  obtain ⟨lcv,lyv,w,col,g⟩ := h
  have pa := (plus_age (show c.age.val < s.U-1 by omega)).1
  have pc : centerDist (plus c) = centerDist c := rfl
  have yl := y.age.isLt
  refine ⟨lcv,lyv,?_,col,fun e => (ng e).elim⟩
  rcases w with ⟨k,z,e,f,i⟩|⟨addr,cross,_,_⟩
  · left
    refine ⟨?_,z,e,f,i⟩
    have yg : y.kind ≠ .germ := fun g => ng (e.mpr g)
    have st := away_step (s := s) D dir c.addr.val
    rw [←z] at st
    by_cases dD : dir = D
    · rw [ite_eq_left dD] at st
      have ky := kin_kind (D := D) lyv yg ly (by omega)
      have ages := outer dD (ky.1 (by omega)).1 st
      have dy := dist_away q y D (by omega)
      simp only [Thirteen.common,Thirteen.ahead,Thirteen.layer,pc,pa] at k ⊢
      rw [dc,dy] at k ⊢
      omega
    · have dD' : dir = !D := by cases dir <;> cases D <;> simp_all
      rw [ite_eq_right dD] at st
      have ky := kin_kind (D := D) lyv yg ly (by omega)
      have who : y.kind.extension D ∨ (y.kind = .member ∧ (y.addr.val:ℤ) = endAddr s D) := by
        by_cases z0 : away s D y.addr.val = 0
        · exact .inr (ky.2 z0)
        · exact .inl (ky.1 (by omega)).1
      have dy := dist_away q y D (by omega)
      simp only [Thirteen.common,Thirteen.ahead,Thirteen.layer,pc,pa] at k ⊢
      rw [dc,dy] at k ⊢
      have ages := inner dD' who (by omega) (by omega)
      omega
  · exfalso
    rcases cross with ⟨a,c0,yU⟩|⟨a,y0,cU⟩
    · refine old c0 (fun mem => ?_) (by omega)
      have law : (0:ℤ) ≤ y.addr ∧ (y.addr:ℤ) < s.Q := by
        have l := ly
        unfold Twelve.legal at l
        rw [mem] at l
        exact l
      unfold Thirteen.ahead at a
      rw [dc] at a
      unfold centerDist center at a
      rcases abs_cases ((y.addr.val:ℤ)-(s.Q:ℤ)/2) with ⟨e1,_⟩|⟨e1,_⟩ <;> rw [e1] at a <;>
        cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at a <;> omega
    · omega

end
end Gacs.Paper.SteadyBirth
