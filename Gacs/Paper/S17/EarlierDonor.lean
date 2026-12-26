module

public import Gacs.Paper.S17.PrefixClock
public import Gacs.Paper.S17.DutyLine

/-! 17.2 → Waiting. A first installation in the opening must have come from behind if the next site was absent. Repeat at most the watched depth, using strictly earlier observations at each real installation. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

variable {pulse : S → Bool} {e : ℕ}

/-- The site was either already present initially or it was occupied
before any occupation of the forward neighbor. This says nothing
about the quality of an old stored grant. -/
def wasAhead (A : Scene s S D) (x : ℤ) (j : Bool) (a b : Time) :=
  ∃ u, a ≤ u ∧ u ≤ b ∧ member A x u ∧
    (u = a ∨ ∀ v, a ≤ v → v ≤ u → ¬member A (near A x j) v)

/-- Within the watched depth there is a legal lattice position for
each predecessor. Once an old shoulder has been reached every later
predecessor is in that same shoulder. -/
theorem Rims.preceding_gen (r : Rims s) (A : Scene s S D) (o : ℤ) (turn : i < r.length)
    (deep : r.rightward = true → n+1 ≤ r.addr i) :
    let i₀ := r.behind i n
    let i₁ := r.behind i (n+1)
    near A (baseAt A o i₀) (!r.rightward) = baseAt A o i₁ ∧
    (¬(r.L ≤ i₀ ∧ i₀ < r.R) →
      (i₀ < r.L ∧ i₁ < r.L) ∨ (r.R ≤ i₀ ∧ r.R ≤ i₁)) := by
  have room := r.staffed turn
  dsimp only
  cases dir : r.rightward
  · simp only [dir,Bool.not_false,Rims.behind,Bool.false_eq_true,ite_false,forward_site]
    exact ⟨by rw [Nat.add_assoc],by have := room.2 dir; omega⟩
  simp only [dir,Bool.not_true,Rims.behind,ite_true]
  have limit := room.1 dir
  have deep := deep dir
  refine ⟨?_,by omega⟩
  rw [show r.addr i - n = (r.addr i - (n+1))+1 by omega,prior_site]

/-- Within the watched depth there is a legal lattice position for
each predecessor. Once an old shoulder has been reached every later
predecessor is in that same shoulder. -/
theorem Rims.preceding (r : Rims s) (A : Scene s S D) (o : ℤ) (turn : i < r.length)
    (h : n < delta) :
    let i₀ := r.behind i n
    let i₁ := r.behind i (n+1)
    near A (baseAt A o i₀) (!r.rightward) = baseAt A o i₁ ∧
    (¬(r.L ≤ i₀ ∧ i₀ < r.R) →
      (i₀ < r.L ∧ i₁ < r.L) ∨ (r.R ≤ i₀ ∧ r.R ≤ i₁)) :=
  r.preceding_gen A o turn (fun dir => by have := ((r.staffed turn).1 dir).1; omega)

/-- At a missing forward target the donor was already present before
that target's first entry. Earlier entries are impossible by retention. -/
theorem ahead (stay : Retained A o a t) (turn : i < rim.length)
    (ready : workingAt A o rim a i) (gap : missingAt A o rim a i)
    (l : rounds A a i ≤ b) (bt : b ≤ t) :
    wasAhead A (rim.point A o i) rim.rightward a b := by
  have first := earlier A a (Nat.le_succ i)
  obtain ⟨u,au,ur,m⟩ := ready
  refine ⟨u,au,ur.trans l,m,Or.inr ?_⟩
  intro v av vu
  rw [rim.aimed A o turn]
  have iq := (rim.motion turn).2.1.trans_le rim.inside
  have last := l.trans bt
  exact fun h => gap _ le_rfl first (stay.stays _ iq v av (vu.trans (ur.trans last))
    h _ (vu.trans ur) last)

/-- In the missing interval, the first real entrance could not have
used the still-empty neighbor. The opposite donor was necessarily a
member earlier and has the same property one position back. -/
theorem ahead_grant (p : Protocol f) (h : Remnant A o rim a t)
    (lo : rim.L ≤ i) (hi : i < rim.R) (bt : b ≤ t)
    (m : wasAhead A (baseAt A o i) j a b) :
    ∃ u, u ≤ b ∧ received A (baseAt A o i) a u (!j) ∧
      Gap15.neighborsAt A (baseAt A o i) (!j) u ∧
      wasAhead A (near A (baseAt A o i) (!j)) j a b := by
  obtain ⟨v,av,vb,alive,first⟩ := m
  obtain ⟨w,aw,wv,sw,new,old⟩ := firstExit (x:=baseAt A o i)
    (P:=fun z => (A.F z).kind ≠ .member) h.ground.regular.right h.ground.regular.finite
    av (h.clear i lo hi) (not_not.mpr alive)
  have ent : Entrance A (baseAt A o i) a w := ⟨aw,sw,not_not.mp new,old⟩
  have no := first.resolve_left (aw.trans_le wv).ne'
  obtain ⟨j₀,u,au,uw,on₀,g,_,siblings₀⟩ := ent.before p h.ground
    (h.hot i lo hi) (wv.trans (vb.trans bt)) (h.small i lo hi)
  have dir : j₀ = !j := by
    have distinct : j₀ ≠ j := by
      rintro rfl
      exact no _ au (uw.le.trans wv) on₀
    cases j <;> cases j₀ <;> first | rfl | exact (distinct rfl).elim
  subst j₀
  refine ⟨w,wv.trans vb,g,siblings₀,u,au,uw.le.trans (wv.trans vb),on₀,Or.inr ?_⟩
  intro y ay yu
  have q₀ := Gap15.back_site A (baseAt A o i) (!j)
  rw [Bool.not_not] at q₀
  rw [show near A (near A (baseAt A o i) (!j)) j = _ from q₀]
  exact ent.old y ay (yu.trans_lt uw)

end
end Gacs.Paper.Seventeen
