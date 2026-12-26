module

public import Cont.Sides
public import Gacs.Paper.Gap15.ClockDoomAdvance

/-! **The order to retire stays on the row.** A member of a real history which is under a late order (the retire bit, at
an age above U-2Q) keeps the order at every call it survives. A newborn copies the order and the age of its donor, and a
donor under a late order gives nothing. So in a window without conversion (`Window.graft`), after a date at which the
whole row stood under the order, every claim of the base is one of these Q members, uninterrupted, and still under the
order: nothing is born into the row any more. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section step
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- The age of a late member with late partners stays late, unless it is the center, frozen, at the last age
(`Doom.aged`, which leaves out the center). -/
theorem aged' (old : Doom.late (cells i).center)
    (all : ∀ r, i.adjacent r → Matched (cells i).center ((cells i).side r) r → Doom.late ((cells i).side r))
    (esc : (cells i).center.frozen.val = 0 ∨ (cells i).center.age.val ≠ s.U-1 ∨ (cells i).center.addr.val ≠ center s) :
    s.U-2*s.Q < (ageOut i).val := by
  rw [ageOut]
  split
  · rename_i pinned
    rw [rephase]
    split
    · rename_i g
      split
      · refine Doom.bounded_adjust _ _ old (Doom.outward g old all) fun up => ?_
        rcases esc.resolve_left pinned.2 with h|h
        · have := (cells i).center.age.isLt
          change (cells i).center.age.val+1 < s.U
          omega
        · exact Doom.inward g old all h up
      exact old
    exact old
  unfold movement marchStep
  dsimp only
  split
  · rename_i g
    rw [(plus_age g.2.2.1).1]
    exact lt_trans old (Nat.lt_succ_self _)
  exact old

/-- **One call of a member under a late order.** If it stays a member, it stays under the order, in two cases: it is not
frozen and not at the last age; or all its matched partners are late, and it is not at once the center, frozen and at the
last age. It clears no mark (`cleared`). -/
theorem doom_forth (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (doom : (cells i).center.doomed = true) (old : Doom.late (cells i).center)
    (calm : ((cells i).center.frozen.val = 0 ∧ (cells i).center.age.val ≠ s.U-1) ∨
      ((∀ r, i.adjacent r → Matched (cells i).center ((cells i).side r) r → Doom.late ((cells i).side r)) ∧
        ((cells i).center.frozen.val = 0 ∨ (cells i).center.age.val ≠ s.U-1 ∨
          (cells i).center.addr.val ≠ center s))) (kept : ¬cleared i) :
    z.core.val.doomed = true ∧ s.U-2*s.Q < z.core.val.age.val := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,t,_⟩
  swap
  · exact (t (.inl doom)).elim
  rw [e] at eq
  have dd : z.core.val.doomed = if decision i then i.center.2.result.doomed else headDoom i :=
    congrArg Head.doomed eq
  have aa : z.core.val.age = ageOut i := congrArg Head.age eq
  have off := old
  unfold Doom.late at off
  have no : ¬decision i := by
    intro same
    rw [same.1] at off
    unfold Level.U Level.stop Level.growing at off
    omega
  have stay : ¬relief i := by
    rintro ⟨c,r,adj,mt,zero⟩
    rcases calm with h|h
    · exact h.2 c
    · have := h.1 r adj mt
      unfold Doom.late at this
      omega
  refine ⟨?_,?_⟩
  · rw [dd,ite_eq_right no,headDoom_end i (by omega) stay kept]
    exact doom
  rw [aa]
  rcases calm with h|h
  · rw [ageOut,ite_eq_right (fun g => g.2 h.1)]
    unfold movement marchStep
    dsimp only
    split
    · rename_i g
      rw [(plus_age g.2.2.1).1]
      exact lt_trans old (Nat.lt_succ_self _)
    exact old
  · exact aged' old h.1 h.2

/-- One call of a member which is not frozen: the age stays, goes up by one, or is the first age of the next period. -/
theorem cold_step (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member)
    (cold : (cells i).center.frozen.val = 0) :
    z.core.val.age.val = (cells i).center.age.val ∨ z.core.val.age.val = (cells i).center.age.val+1 ∨
      z.core.val.age.val = 0 := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at eq
    have aa : z.core.val.age = ageOut i := congrArg Head.age eq
    rw [aa,ageOut,ite_eq_right (fun g => g.2 cold)]
    unfold movement marchStep
    dsimp only
    split
    · rename_i g
      exact .inr (.inl (plus_age g.2.2.1).1)
    · exact .inl rfl
  · rw [e] at eq
    exact .inr (.inr (congrArg (fun h => h.age.val) eq))

end step

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m m₀ S K b : ℕ} {t u : Time} {dir : Bool}

/-- The donor of a new member: the site was latent, the donor is a member at the next address on its side, and it is not
under a late order. -/
theorem donor_of {x : ℤ} (f : funded j.s) (h : Ingress j.A x u t dir) (m : member j.A x t) :
    (j.A.F (j.A.h x u)).kind = .latent ∧ member j.A (near j.A x dir) u ∧ ¬lateOrder j (near j.A x dir) u ∧
      (j.A.F (j.A.h (near j.A x dir) u)).addr.val = (j.A.F (j.A.h x t)).addr.val + sign dir := by
  obtain ⟨lat,_,give,_⟩ := h.issued m (j.protocol f).heal
  have site := donorSite h
  obtain ⟨caller,ex⟩ : ∃ caller, explains (Gap15.seen j.A x u) (atCell j.A ⟨x,t⟩) caller dir := by
    rcases h.2.1 with ⟨_,g⟩|⟨_,g⟩ <;> exact ⟨_,g⟩
  have pos : (Gap15.seen j.A x u).side dir = j.A.F (j.A.h (near j.A x dir) u) := congrArg j.A.F site
  have ad := ex.2.2.1
  rw [pos] at ad
  have mem : (j.A.F (j.A.h (near j.A x dir) u)).kind = .member := give.1
  refine ⟨lat,mem,?_,ad⟩
  rintro ⟨_,b,c⟩
  refine give.2.2.2.2.2.1 ⟨?_,?_⟩
  · exact (congrArg (fun q => q.doomed) (j.fields.actor (j.A.h (near j.A x dir) u))).trans b
  · exact c.trans_eq (congrArg (fun q => q.age.val) (j.fields.actor (j.A.h (near j.A x dir) u))).symm

theorem claim_span (c : claim j z k t) : 0 ≤ k ∧ k < j.s.Q := by
  have := (j.registered c.1).2
  rw [show (j.markAt (pt j z k) t).toCell.addr.val = k from c.2] at this
  exact this

/-- The row at the date m: all Q claims stand under a late order, none is frozen, the center is the oldest; and one date
before, the center was not frozen and more than Q ages before the end of its period. -/
structure Fresh (j : Stage p d) (z : ℤ) (a m : ℕ) : Prop where
  row : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a m) ∧ lateOrder j (pt j z k) (date a m) ∧
    (j.A.F (j.A.h (pt j z k) (date a m))).frozen.val = 0 ∧
    (j.A.F (j.A.h (pt j z k) (date a m))).age.val ≤ (j.A.F (j.A.h (pt j z (center j.s)) (date a m))).age.val
  before : ∃ m', m = m'+1 ∧ claim j z (center j.s) (date a m') ∧
    (j.A.F (j.A.h (pt j z (center j.s)) (date a m'))).frozen.val = 0 ∧
    (j.A.F (j.A.h (pt j z (center j.s)) (date a m'))).age.val+j.s.Q < j.s.U
  /-- The marks are older than one upper dwell. -/
  prior : ∀ i, i ≤ m → m ≤ i+highN j.s → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).doomed = true

/-- The center of the row is not frozen while it stands at the last age. -/
def CrestCold (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop := ∀ n ≤ N, claim j z (center j.s) (date a n) →
  (j.A.F (j.A.h (pt j z (center j.s)) (date a n))).age.val = j.s.U-1 →
    (j.A.F (j.A.h (pt j z (center j.s)) (date a n))).frozen.val = 0

/-- From m₀ to n the Q claims of the base stand without a break, each under a late order. -/
def Stuck (j : Stage p d) (z : ℤ) (a m₀ n : ℕ) : Prop := ∀ i, m₀ ≤ i → i ≤ n → ∀ k : ℤ, 0 ≤ k → k < j.s.Q →
  claim j z k (date a i) ∧ lateOrder j (pt j z k) (date a i)

namespace Window
variable (W : Window j z a N)
include W

/-- One date of a claim which is not frozen and is more than Q ages before the end of its period. -/
theorem below_step (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : highN j.s ≤ n+1) (nN : n+1 ≤ N)
    (c0 : claim j z k (date a n)) (c1 : claim j z k (date a (n+1)))
    (cold : (j.A.F (j.A.h (pt j z k) (date a n))).frozen.val = 0)
    (low : (j.A.F (j.A.h (pt j z k) (date a n))).age.val+j.s.Q < j.s.U) :
    (j.A.F (j.A.h (pt j z k) (date a (n+1)))).age.val+j.s.Q ≤ j.s.U := by
  by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
  · rw [same]
    exact low.le
  have sw := next_date same
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) late nN sw (.inl c0.1)
  have S := C.spread
  have un := C.lt
  have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
  rw [held] at cold low
  have m0 : (j.A.F (j.A.h (pt j z k) (date a u))).kind = .member := by rw [← held]; exact c0.1
  have step := cold_step (j.physical (atTime j.A.h (date a u)) (pt j z k) _ C.made) m0 c1.1 cold
  change (j.A.F (j.A.h (pt j z k) (date a (n+1)))).age.val = (j.A.F (j.A.h (pt j z k) (date a u))).age.val ∨
    (j.A.F (j.A.h (pt j z k) (date a (n+1)))).age.val = (j.A.F (j.A.h (pt j z k) (date a u))).age.val+1 ∨
    (j.A.F (j.A.h (pt j z k) (date a (n+1)))).age.val = 0 at step
  omega

end Window

end
end Gacs.Paper.SteadyBirth
