module

public import Cont.Convert2

/-! **The conversion passes over the row.** `Paced.seam_moves`: an arm cell beside a claim has become a claim 533 upper
dwells later, if neither of the two dies. (While it stands before the last age it is no sibling of the claim, by
`Seam.ages`; an old arm cell with an open inner side does not stand for 266 upper dwells; at the last age it does not
stand for 267 upper dwells.) `Paced.wave`: so a mixed row with one claim consists of claims only after 533 upper dwells
for each position, if no cell of it dies.

`Paced` lists what is used of the strip: tested and guarded pitches, and the two purge clocks of an arm cell. A clean
strip has them (`Clean.paced` in `Convert4`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {t u w : Time} {D dir : Bool}

/-- The pitches of the row are watched, an arm cell does not stand at the last age for 267 upper dwells, and an old arm
cell before the last age has a sibling on each inner side at some date of each 266 upper dwells. -/
structure Paced (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop where
  watched : Watched j z a N
  burnt : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ m n : ℕ, m+267*highN j.s ≤ n → n ≤ N →
    (∀ i, m ≤ i → i ≤ n → liveAt j z k (date a i) ∧ ¬member j.A (pt j z k) (date a i)) →
    (atCell j.A ⟨pt j z k,date a m⟩).age.val ≠ j.s.U-1
  partner : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ (dir : Bool) (m n : ℕ), m+266*highN j.s ≤ n → n ≤ N →
    (∀ i, m ≤ i → i ≤ n → liveAt j z k (date a i) ∧ ¬member j.A (pt j z k) (date a i)) →
    (∀ i, m ≤ i → i ≤ n → stopAt j.s < (atCell j.A ⟨pt j z k,date a i⟩).age.val ∧
      (atCell j.A ⟨pt j z k,date a i⟩).age.val < j.s.U-1) →
    ¬endCell dir (atCell j.A ⟨pt j z k,date a n⟩).toHead →
    ∃ i, m ≤ i ∧ i ≤ n ∧
      siblings (atCell j.A ⟨pt j z k,date a i⟩) (atCell j.A ⟨Gap15.near j.A (pt j z k) dir,date a i⟩) dir

namespace Paced
variable (P : Paced j z a N)
include P

/-- **The seam moves.** An arm cell beside a claim has become a claim itself 533 upper dwells later, if neither cell
dies in between. -/
theorem seam_moves (nN : n+533*highN j.s ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (l0 : 0 ≤ mate k dir) (lQ : mate k dir < j.s.Q)
    (c : claim j z k (date a n)) (h : mixedAt j z D (mate k dir) (date a n))
    (alive : ∀ i, n < i → i ≤ n+533*highN j.s → liveAt j z k (date a i) ∧ liveAt j z (mate k dir) (date a i)) :
    claim j z (mate k dir) (date a (n+533*highN j.s)) := by
  have H := (low_pos j.s).trans_le (low_high j.s)
  have mix (i : ℕ) (x : n ≤ i) (y : i ≤ n+533*highN j.s) : mixedAt j z D (mate k dir) (date a i) := by
    induction i, x using Nat.le_induction with
    | base => exact h
    | succ i x ih => exact (P.watched.mixed_step (by omega) l0 lQ (ih (by omega)) (alive (i+1) (by omega) y).2).1
  by_contra no
  have ar (i : ℕ) (x : n ≤ i) (y : i ≤ n+533*highN j.s) : armAt j z D (mate k dir) (date a i) := by
    refine (mix i x y).resolve_right fun q => no ?_
    exact P.watched.claim_on y nN l0 lQ q fun r a b => (alive r (by omega) b).2
  have arm (i : ℕ) (x : n ≤ i) (y : i ≤ n+533*highN j.s) :
      liveAt j z (mate k dir) (date a i) ∧ ¬member j.A (pt j z (mate k dir)) (date a i) :=
    ⟨(ar i x y).live,fun q => Kind.noConfusion
      ((show (atCell j.A ⟨pt j z (mate k dir),date a i⟩).kind = .member from q).symm.trans (ar i x y).1)⟩
  have top : (atCell j.A ⟨pt j z (mate k dir),date a (n+266*highN j.s)⟩).age.val ≠ j.s.U-1 :=
    P.burnt _ l0 lQ (n+266*highN j.s) (n+533*highN j.s) (by omega) nN fun i x y => arm i (by omega) y
  have lt (i : ℕ) : (atCell j.A ⟨pt j z (mate k dir),date a i⟩).age.val < j.s.U :=
    (atCell j.A ⟨pt j z (mate k dir),date a i⟩).age.isLt
  have mono (i : ℕ) (x : n ≤ i) (y : i ≤ n+266*highN j.s) :=
    P.watched.arm_ages (n := i) (m := n+266*highN j.s) y (by omega) l0 lQ fun r a b => ar r (by omega) (by omega)
  have inner : ¬endCell (!dir) (atCell j.A ⟨pt j z (mate k dir),date a (n+266*highN j.s)⟩).toHead := by
    intro e
    have e : ((atCell j.A ⟨pt j z (mate k dir),date a (n+266*highN j.s)⟩).addr.val:ℤ)%(j.s.Q:ℤ) = endAddr j.s (!dir) := e
    rw [(ar _ (by omega) (by omega)).2.1,Int.add_mul_emod_self_right,Int.emod_eq_of_lt l0 lQ] at e
    unfold endAddr at e
    cases dir <;> simp only [mate,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at e l0 lQ <;> omega
  obtain ⟨i,ni,iN,sib⟩ := P.partner _ l0 lQ (!dir) n (n+266*highN j.s) (by omega) (by omega)
    (fun i x y => arm i x (by omega))
    (fun i x y => ⟨(ar i x (by omega)).2.2,by have := mono i x y; have := lt (n+266*highN j.s); omega⟩) inner
  have back : Gap15.near j.A (pt j z (mate k dir)) (!dir) = pt j z k := by
    rw [near_mate]
    congr 1
    cases dir <;> simp only [mate,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;> ring
  rw [back] at sib
  have ci : claim j z k (date a i) := P.watched.claim_on ni (by omega) k0 kQ c fun r a b => (alive r a (by omega)).1
  have e : mate k dir = k+sign dir := by
    cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]; ring
  have ai := ar i ni (by omega)
  have Sm : Seam (atCell j.A ⟨pt j z k,date a i⟩) (atCell j.A ⟨pt j z (mate k dir),date a i⟩) D dir k :=
    ⟨ci.1,ai.1,ci.2,by rw [ai.2.1,e],k0,kQ,by rw [←e]; exact l0,by rw [←e]; exact lQ⟩
  have sw := Thirteen.swap _ _ _ sib
  rw [Bool.not_not] at sw
  have old : (atCell j.A ⟨pt j z (mate k dir),date a i⟩).age.val = j.s.U-1 := (Sm.ages sw).2
  have := mono i ni iN
  have := lt (n+266*highN j.s)
  omega

/-- **The wave.** A mixed row with a claim consists of claims only, 533 upper dwells for each position later, if no
cell of it dies in between. -/
theorem wave (nN : n+533*(j.s.Q*highN j.s) ≤ N) (h : mixed j z D (date a n)) {l : ℤ} (l0 : 0 ≤ l) (lQ : l < j.s.Q)
    (c : claim j z l (date a n))
    (alive : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ i, n < i → i ≤ n+533*(j.s.Q*highN j.s) → liveAt j z k (date a i)) :
    ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a (n+533*(j.s.Q*highN j.s))) := by
  have H := (low_pos j.s).trans_le (low_high j.s)
  have reach (r : ℕ) (rQ : r < j.s.Q) (dir : Bool) (b0 : 0 ≤ l+r*sign dir) (bQ : l+r*sign dir < j.s.Q) :
      claim j z (l+r*sign dir) (date a (n+533*(r*highN j.s))) := by
    induction r with
    | zero => simpa using c
    | succ r ih =>
      have b : 0 ≤ l+r*sign dir ∧ l+r*sign dir < j.s.Q := by
        cases dir <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at b0 bQ ⊢ <;> push_cast at b0 bQ <;>
          constructor <;> omega
      have e : l+((r+1:ℕ):ℤ)*sign dir = mate (l+r*sign dir) dir := by
        cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring
      have m1 := Nat.mul_le_mul_right (highN j.s) (show r+1 ≤ j.s.Q by omega)
      rw [Nat.add_mul,Nat.one_mul] at m1
      rw [e] at b0 bQ ⊢
      have t : n+533*((r+1)*highN j.s) = n+533*(r*highN j.s)+533*highN j.s := by rw [Nat.add_mul,Nat.one_mul]; omega
      rw [t]
      have mx := P.watched.mixed_on (m := n+533*(r*highN j.s)) (by omega) (by omega) h
        (fun k k0 kQ i x y => alive k k0 kQ i x (by omega)) _ b0 bQ
      exact P.seam_moves (by omega) b.1 b.2 b0 bQ (ih (by omega) b.1 b.2) mx fun i x y =>
        ⟨alive _ b.1 b.2 i (by omega) (by omega),alive _ b0 bQ i (by omega) (by omega)⟩
  intro k k0 kQ
  obtain ⟨dir,r,e,rQ⟩ : ∃ (dir : Bool) (r : ℕ), k = l+r*sign dir ∧ r < j.s.Q := by
    rcases le_total l k with q|q
    · exact ⟨true,(k-l).toNat,by simp only [sign,ite_true]; omega,by omega⟩
    · exact ⟨false,(l-k).toNat,by simp only [sign,Bool.false_eq_true,ite_false]; omega,by omega⟩
  subst e
  have m1 := Nat.mul_le_mul_right (highN j.s) rQ.le
  exact P.watched.claim_on (n := n+533*(r*highN j.s)) (by omega) nN k0 kQ (reach r rQ dir k0 kQ) fun i x y =>
    alive _ k0 kQ i (by omega) y

end Paced
end
end Gacs.Paper.SteadyBirth
