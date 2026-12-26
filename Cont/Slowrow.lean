module

public import Cont.Turned11
public import Cont.Ripens

/-! **The members of a standing row age slowly.** A member which is not frozen goes one age up in 132 changes at least, and its
changes are a lower dwell apart. So on a stretch the end cell of the sender spends more than 132 lower dwells on each age. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {t : Time}

/-- The changes left to the next age of the clock. -/
def waitAt (j : Stage p d) (x : ℤ) (t : Time) : ℕ := (j.cell (j.A.h x t)).2.marchWait.val

/-- **A member which is not frozen ages slowly.** -/
theorem Site.slow_member (S : Site j (pt j z k) a N) (mn : m ≤ n) (nN : n ≤ N) (on : ∀ q, m ≤ q → q ≤ n → claim j z k (date a q))
    (cold : ∀ q, m ≤ q → q ≤ n → (j.A.F (j.A.h (pt j z k) (date a q))).frozen.val = 0)
    (low : ∀ q, m ≤ q → q ≤ n → rowAge j z a k q+2 ≤ j.s.U) :
    ∃ K, 132*rowAge j z a k n ≤ 132*rowAge j z a k m+132+K ∧ K*lowN j.s+m ≤ n+lowN j.s := by
  have key : ∃ K, 132*rowAge j z a k n+waitAt j (pt j z k) (date a m) ≤ 132*rowAge j z a k m+waitAt j (pt j z k) (date a n)+K ∧
      (K = 0 ∨ ∃ K' c', K = K'+1 ∧ m < c' ∧ c' ≤ n ∧ switch j.A.h (pt j z k) (date a c') ∧ m+1+K'*lowN j.s ≤ c') := by
    induction n, mn using Nat.le_induction with
    | base => exact ⟨0,le_rfl,.inl rfl⟩
    | succ n mn ih =>
      obtain ⟨K,le,far⟩ := ih (by omega) (fun q x y => on q x (by omega)) (fun q x y => cold q x (by omega)) (fun q x y => low q x (by omega))
      have x := on n mn (by omega)
      have y := on (n+1) (by omega) le_rfl
      by_cases st : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
      · have e1 : rowAge j z a k (n+1) = rowAge j z a k n := by unfold rowAge; rw [st]
        have e2 : waitAt j (pt j z k) (date a (n+1)) = waitAt j (pt j z k) (date a n) := by unfold waitAt; rw [st]
        refine ⟨K,by rw [e1,e2]; exact le,far.imp id fun ⟨K',c',h1,h2,h3,h4⟩ => ⟨K',c',h1,h2,by omega,h4⟩⟩
      have far' : ∃ K', K+1 = K'+1 ∧ m < n+1 ∧ n+1 ≤ n+1 ∧ switch j.A.h (pt j z k) (date a (n+1)) ∧ m+1+K'*lowN j.s ≤ n+1 := by
        refine ⟨K,rfl,by omega,le_rfl,step_switch st,?_⟩
        rcases far with rfl|⟨K',c',rfl,h2,h3,h4,h5⟩
        · omega
        · have gap := S.spaced (by omega : n+1 ≤ N) h3 h4 (step_switch st) x.live
          rw [Nat.succ_mul]
          omega
      obtain ⟨u,r,same⟩ := S.follows (by omega : n+1 ≤ N) st y.live
      have f : Follows (j.readControl (pt j z k) u) (j.cell (j.A.h (pt j z k) (date a (n+1)))).2 :=
        j.physical (atTime j.A.h u) _ _ r.called
      have g : (j.readControl (pt j z k) u).center.2.kind = .member := ((claim_congr same).mpr x).1
      have hc : (cells (j.readControl (pt j z k) u)).center = atCell j.A ⟨pt j z k,date a n⟩ := by
        change atCell j.A ⟨pt j z k,u⟩ = _
        unfold atCell; rw [same]
      have wr : (j.readControl (pt j z k) u).center.2.marchWait.val = waitAt j (pt j z k) (date a n) := by
        change (j.cell (j.A.h (pt j z k) u)).2.marchWait.val = _
        rw [same]; rfl
      have ln : (atCell j.A ⟨pt j z k,date a n⟩).age.val+2 ≤ j.s.U := low n mn (by omega)
      have lowc : (cells (j.readControl (pt j z k) u)).center.age.val < j.s.U-1 := by rw [hc]; omega
      refine ⟨K+1,?_,.inr (far'.imp fun K' h => ⟨n+1,h⟩)⟩
      rcases plain_march f g y.1 lowc (by rw [hc]; exact cold n mn (by omega)) with ⟨one,_,ag,wn⟩|⟨_,ag,wn⟩
      · have new : rowAge j z a k (n+1) = (cells (j.readControl (pt j z k) u)).center.age.val+1 := ag
        rw [hc] at new
        have new' : rowAge j z a k (n+1) = rowAge j z a k n+1 := new
        have wn' : waitAt j (pt j z k) (date a (n+1)) = 132 := wn
        rw [wr] at one
        omega
      · have new : rowAge j z a k (n+1) = (cells (j.readControl (pt j z k) u)).center.age.val := ag
        rw [hc] at new
        have new' : rowAge j z a k (n+1) = rowAge j z a k n := new
        have wn' : waitAt j (pt j z k) (date a (n+1)) = _ := wn
        rw [wr] at wn'
        have : waitAt j (pt j z k) (date a n) ≤ waitAt j (pt j z k) (date a (n+1))+1 := by
          rw [wn']
          split_ifs <;> omega
        omega
  obtain ⟨K,le,far⟩ := key
  have lim : waitAt j (pt j z k) (date a n) < 133 := (j.cell (j.A.h (pt j z k) (date a n))).2.marchWait.isLt
  refine ⟨K,by omega,?_⟩
  rcases far with rfl|⟨K',c',rfl,h2,h3,_,h5⟩
  · omega
  · rw [Nat.succ_mul]
    omega

end
end Gacs.Paper.SteadyBirth
