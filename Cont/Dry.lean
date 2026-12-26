module

public import Cont.Real

/-! The conditions of a window from physical facts: clean pitches, no other kind at the last age on the row, and a central
member which is not retired by Finish. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n : ℕ} {t u w : Time} {dir : Bool}

/-- A live cell which is not a member. -/
def arm (j : Stage p d) (x : ℤ) (t : Time) : Prop :=
  (j.A.F (j.A.h x t)).kind.live ∧ (j.A.F (j.A.h x t)).kind ≠ .member

/-- The raw address. -/
def rawAt (j : Stage p d) (x : ℤ) (t : Time) : ℤ := (atCell j.A ⟨x,t⟩).addr.val

/-- An arm which Finish would turn into the claim k of the base z. -/
def aimed (j : Stage p d) (z k : ℤ) (t : Time) : Prop := arm j (pt j z k) t ∧ rawAt j (pt j z k) t%(j.s.Q:ℤ) = k

/-- No arm which is aimed at the claim k of the base z stands at the last age at time t. -/
def cold (j : Stage p d) (z k : ℤ) (t : Time) : Prop :=
  aimed j z k t → (j.A.F (j.A.h (pt j z k) t)).age.val < j.s.U-1

/-- An aimed cell which is not at the last age does not become a claim. -/
theorem no_finish (r : PhysicalRead j.A (pt j z k) u w) (c : cold j z k u) (old : ¬member j.A (pt j z k) u)
    (new : claim j z k w) : (j.A.F (j.A.h (pt j z k) u)).kind = .latent := by
  have f := j.physical (atTime j.A.h u) (pt j z k) _ r.called
  by_cases live : (j.A.F (j.A.h (pt j z k) u)).kind.live
  · exfalso
    have nl : (j.A.F (j.A.h (pt j z k) w)).kind.live := by
      rw [show (j.A.F (j.A.h (pt j z k) w)).kind = .member from new.1]; trivial
    rcases (f.survivor live nl).2 with ⟨no,eq⟩|⟨e,_,eq⟩
    · have head := congrArg Head.kind (f.head nl.1)
      rw [eq] at head
      exact old (head.symm.trans new.1)
    · refine (c ⟨⟨live,old⟩,?_⟩).ne e.1
      have head := congrArg (fun q : Head _ => (q.addr:ℤ)) (f.head nl.1)
      rw [eq] at head
      exact head.symm.trans new.2
  · by_contra other
    have vac : (j.A.F (j.A.h (pt j z k) u)).kind = .vac := by
      by_contra q
      exact live ⟨q,other⟩
    have := (f.canonical vac (by
      change (j.A.F (j.A.h (pt j z k) w)).kind ≠ .vac
      rw [show (j.A.F (j.A.h (pt j z k) w)).kind = .member from new.1]; decide)).1
    have this : (j.A.F (j.A.h (pt j z k) w)).kind = .latent := this
    rw [show (j.A.F (j.A.h (pt j z k) w)).kind = .member from new.1] at this
    exact Kind.noConfusion this

/-- The physical conditions of a window. -/
structure DryRow (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  tests : ∀ k : ℤ, -2 ≤ k → k ≤ j.s.Q+1 → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨pt j z k,v⟩ ∧ guard j.A.M j.A.h (pt j z k) v true
  cold : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ v : Time, date a 0 ≤ v+j.s.high → v ≤ date a N → cold j z k v

theorem DryRow.window (D : DryRow j z a N) : Window j z a N where
  fund := D.fund
  warm := D.warm
  tests := D.tests
  graft k k0 kQ u w l h r old new := no_finish r (D.cold k k0 kQ u (l.trans r.short.le) (r.before.le.trans h)) old new
  pure k dir t l h c inner hit := by
    by_contra other
    have r := claim_range c
    have side : SteadyBirth.inner j k dir := by_contra fun q => inner ((end_iff c r.1 r.2).mpr q)
    have low : 0 ≤ mate k dir ∧ mate k dir < j.s.Q := by
      cases dir
      · change 0 < k at side
        simp only [mate,Bool.false_eq_true,ite_false]; omega
      · change k < j.s.Q-1 at side
        simp only [mate,ite_true]; omega
    have hit' : siblings (atCell j.A ⟨pt j z k,t⟩) (atCell j.A ⟨pt j z (mate k dir),t⟩) dir := by
      rw [←near_mate]; exact hit
    rw [near_mate] at other
    have next : mate k dir = k+Twelve.sign dir := by
      cases dir <;> simp only [mate,Twelve.sign,Bool.false_eq_true,ite_false,ite_true]; ring
    have own : ((atCell j.A ⟨pt j z k,t⟩).addr.val:ℤ) = k := c.2
    have aim : rawAt j (pt j z (mate k dir)) t%(j.s.Q:ℤ) = mate k dir := by
      rcases hit'.2.2.1 with s|s
      · have : rawAt j (pt j z (mate k dir)) t = _ := s.2.1
        rw [this,own,←next,Int.emod_eq_of_lt low.1 low.2]
      · have : rawAt j (pt j z (mate k dir)) t%(j.s.Q:ℤ) = ((atCell j.A ⟨pt j z k,t⟩).addr.val:ℤ)%(j.s.Q:ℤ)+_ := s.address
        rw [this,own,Int.emod_eq_of_lt r.1 r.2,←next]
    exact Seventeen.missed (Control.legal_actor (j.cell (j.A.h (pt j z k) t)))
      (Control.legal_actor (j.cell (j.A.h (pt j z (mate k dir)) t))) c.1 other
      (D.cold _ low.1 low.2 t (l.trans le_self_add) h ⟨⟨hit'.2.1,other⟩,aim⟩) inner hit'

end
end Gacs.Paper.SteadyBirth
