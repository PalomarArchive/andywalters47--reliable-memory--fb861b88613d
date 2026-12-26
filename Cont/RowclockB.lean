module

public import Cont.Retired4

/-! One call of a member under the order to retire, or below the last age, as a count of the calls left to its next age; and when a neighbour
holds a cell which is not a germ, has a positive age and is below the last age. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- **One call of a member below the last age**, not frozen, which stays a member: the plain March, as `order_march`
for a member under the order. No cut is paid and Finish does not end the period before the last age. -/
theorem plain_march (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (low : (cells i).center.age.val < s.U-1) (cold : (cells i).center.frozen.val = 0) :
    (i.center.2.marchWait.val = 1 ∧ mayMarch (cells i) ∧ z.core.val.age.val = (cells i).center.age.val+1 ∧
        z.marchWait.val = 132) ∨
      (¬(i.center.2.marchWait.val = 1 ∧ mayMarch (cells i)) ∧ z.core.val.age.val = (cells i).center.age.val ∧
        z.marchWait.val = if i.center.2.marchWait.val = 0 then 132
          else if i.center.2.marchWait.val ≤ 65 ∧ ¬mayMarch (cells i) then 65 else i.center.2.marchWait.val-1) := by
  have nc : ¬atCut i := fun c => by
    unfold atCut Twelve.cut at c
    omega
  have no : ¬ending i := fun e => nc e.1
  have unpaid : ¬paidCut i := fun q => nc q.1
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have clock : z.marchWait = (movement i).2 := by
    have mc : marchClock i = (movement i).2 := by rw [march_member i m,ite_eq_right unpaid]
    rw [← mc]
    obtain ⟨v,rfl⟩ := f.on next.1
    rw [put_march]
    have c : (change i).kind.live := by
      have := f.kind
      rwa [this] at next
    have go : Control.continuing i (change i) := ⟨live,c⟩
    change (if Control.continuing i (change i) then if ending i then loaded p₁ else marchClock i else _) = _
    rw [ite_eq_left go,ite_eq_right no]
  have eq := f.head next.1
  have age : z.core.val.age = (movement i).1.age := by
    rcases (f.survivor live next).2 with ⟨_,e⟩|⟨y,_⟩
    · rw [e] at eq
      have aa : z.core.val.age = ageOut i := congrArg Head.age eq
      rw [aa,ageOut,ite_eq_right (fun g => g.2 cold)]
    · exact (no y).elim
  unfold movement at age clock
  rcases march_cases (cells i) i.center.2.marchWait with ⟨c1,M,e⟩|⟨not,e1,e2⟩
  · rw [e] at age clock
    exact .inl ⟨c1,M,by rw [age]; exact (plus_age M.2.1).1,by rw [clock]; rfl⟩
  · rw [e1] at age
    exact .inr ⟨not,by rw [age],by rw [clock]; exact e2⟩

/-- **One call of a member**, not frozen, which stays a member and is under the order or below the last age, in calls left. The age stays or goes one
up. If it stays, the calls left go down or stay in the last 65; and they go down when nothing holds the member. -/
theorem calm_owed (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0)
    (mode : (cells i).center.doomed = true ∨ (cells i).center.age.val < s.U-1) :
    (z.core.val.age.val = (cells i).center.age.val ∨ z.core.val.age.val = (cells i).center.age.val+1) ∧
      (z.core.val.age.val = (cells i).center.age.val →
        marchLeft z.marchWait ≤ max (marchLeft i.center.2.marchWait-1) 65 ∧
          (unheld (cells i) → (cells i).center.age.val < s.U-1 →
            marchLeft z.marchWait < marchLeft i.center.2.marchWait)) := by
  have lim := i.center.2.marchWait.isLt
  have p : p₁ = 132 := rfl
  have ml : ∀ w : Counter p₁, marchLeft w = if w.val = 0 then 133 else w.val := fun _ => rfl
  have om := mode.elim (fun ord => order_march f m m' ord cold) (fun low => plain_march f m m' low cold)
  rcases om with ⟨_,_,ag,_⟩|⟨no,ag,w⟩
  · exact ⟨.inr ag,fun same => by omega⟩
  refine ⟨.inl ag,fun _ => ?_⟩
  have v : (z.marchWait.val = 132 ∧ i.center.2.marchWait.val = 0) ∨
      (z.marchWait.val = 65 ∧ i.center.2.marchWait.val ≤ 65 ∧ i.center.2.marchWait.val ≠ 0 ∧ ¬mayMarch (cells i)) ∨
      (z.marchWait.val = i.center.2.marchWait.val-1 ∧ 2 ≤ i.center.2.marchWait.val) := by
    rw [w]
    by_cases h0 : i.center.2.marchWait.val = 0
    · rw [ite_eq_left h0]; exact .inl ⟨rfl,h0⟩
    rw [ite_eq_right h0]
    by_cases h1 : i.center.2.marchWait.val ≤ 65 ∧ ¬mayMarch (cells i)
    · rw [ite_eq_left h1]; exact .inr (.inl ⟨rfl,h1.1,h0,h1.2⟩)
    rw [ite_eq_right h1]
    refine .inr (.inr ⟨rfl,?_⟩)
    by_contra small
    have c1 : i.center.2.marchWait.val = 1 := by omega
    exact h1 ⟨by omega,fun M => no ⟨c1,M⟩⟩
  have lz : marchLeft z.marchWait = if z.marchWait.val = 0 then 133 else z.marchWait.val := ml _
  have li : marchLeft i.center.2.marchWait =
    if i.center.2.marchWait.val = 0 then 133 else i.center.2.marchWait.val := ml _
  have vals : (marchLeft z.marchWait = 132 ∧ marchLeft i.center.2.marchWait = 133) ∨
      (marchLeft z.marchWait = 65 ∧ 1 ≤ marchLeft i.center.2.marchWait ∧ ¬mayMarch (cells i)) ∨
      (marchLeft z.marchWait+1 = marchLeft i.center.2.marchWait ∧ 1 ≤ marchLeft z.marchWait) := by
    rcases v with ⟨a,b⟩|⟨a,b,c,d⟩|⟨a,b⟩
    · exact .inl ⟨by rw [lz,a]; rfl,by rw [li,ite_eq_left b]⟩
    · exact .inr (.inl ⟨by rw [lz,a]; rfl,by rw [li,ite_eq_right c]; omega,d⟩)
    · have e1 : marchLeft z.marchWait = z.marchWait.val := by rw [lz,ite_eq_right (by omega)]
      have e2 : marchLeft i.center.2.marchWait = i.center.2.marchWait.val := by rw [li,ite_eq_right (by omega)]
      exact .inr (.inr ⟨by omega,by omega⟩)
  refine ⟨?_,fun free low => ?_⟩
  · rcases vals with ⟨a,b⟩|⟨a,b,_⟩|⟨a,b⟩ <;> omega
  · have M : mayMarch (cells i) := ⟨cold,low,fun r x y => .inl (free r x y)⟩
    rcases vals with ⟨a,b⟩|⟨a,b,d⟩|⟨a,b⟩
    · omega
    · exact (d M).elim
    · omega

/-- After a call of a member which stays a member the counter is not spoiled: at most 132 calls are left. -/
theorem calm_fresh (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0)
    (mode : (cells i).center.doomed = true ∨ (cells i).center.age.val < s.U-1) : marchLeft z.marchWait ≤ 132 := by
  have p : p₁ = 132 := rfl
  have ml : ∀ w : Counter p₁, marchLeft w = if w.val = 0 then 133 else w.val := fun _ => rfl
  have om := mode.elim (fun ord => order_march f m m' ord cold) (fun low => plain_march f m m' low cold)
  rcases om with ⟨_,_,_,w⟩|⟨_,ag,_⟩
  · rw [ml,w]; simp
  · have := ((calm_owed f m m' cold mode).2 ag).1
    have := (march_range i.center.2.marchWait).2
    omega

/-- **Nothing holds a cell** below the last age which is not on the young side of a cut, when each sibling nearer to the centre is one age
ahead and each sibling farther from it has caught up. -/
theorem member_loose {c y : Thirteen.Cell s} {dir : Bool} (h : siblings c y dir) (ng : c.kind ≠ .germ)
    (noCut : ¬(c.age.val = 0 ∧ y.age.val = s.U-1)) (low : c.age.val+1 < s.U)
    (inner : y.addr.val = c.addr.val+sign dir → centerDist y < centerDist c → c.age.val+1 ≤ y.age.val)
    (outer : y.addr.val = c.addr.val+sign dir → centerDist c < centerDist y → c.age.val ≤ y.age.val) :
    siblings (plus c) y dir := by
  obtain ⟨lcv,lyv,w,col,g⟩ := h
  have pa := (plus_age (show c.age.val < s.U-1 by omega)).1
  have pc : centerDist (plus c) = centerDist c := rfl
  refine ⟨lcv,lyv,?_,col,fun e => (ng e).elim⟩
  rcases w with ⟨k,z,e,f,i⟩|⟨addr,cross,_,_⟩
  · left
    refine ⟨?_,z,e,f,i⟩
    simp only [Thirteen.common,Thirteen.ahead,Thirteen.layer,pc,pa] at k ⊢
    rcases k with ⟨a,l⟩|⟨a,l⟩
    · have := outer z a
      exact .inl ⟨a,by omega,by omega⟩
    · have := inner z a
      exact .inr ⟨a,by omega,by omega⟩
  · exfalso
    rcases cross with ⟨_,c0,yU⟩|⟨_,_,cU⟩
    · exact noCut ⟨c0,yU⟩
    · omega

end
end Gacs.Paper.SteadyBirth
