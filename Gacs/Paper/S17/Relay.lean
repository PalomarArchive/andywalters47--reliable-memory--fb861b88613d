module

public import Gacs.Paper.S17.Charge

/-! Lemma 17.2 → §20.2. Use the actual rim selection over
the whole interval, independently of which side accepts first.
Keep the local tests, protection and clock inputs separate. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t : Time}
    {z : Issuer s A.M} {p : Portal s A.M} {f : Gap15.Fields A} {r : Rims s}

def baseAt (A : Scene s S D) (x : ℤ) (i : ℕ) := x+(i:ℤ)*A.M.B

/-- Members visible after Purge have the legal addresses and
are retained through the seam check. This is the survival input,
not a guarantee of any new member in the gap. -/
structure Retained (A : Scene s S D) (x : ℤ) (a t : Time) : Prop where
  stays : ∀ i, i < s.Q → ∀ b, a ≤ b → b ≤ t → member A (baseAt A x i) b →
    ∀ u, b ≤ u → u ≤ t → member A (baseAt A x i) u
  aligned : ∀ i, i < s.Q → ∀ u, a ≤ u → u ≤ t → member A (baseAt A x i) u →
    (A.F (A.h (baseAt A x i) u)).addr.val = (i:ℤ)

/-- The physical facts used while a donor waits for a still
missing target. These are the rear link, exclusion of a false
crossing at a damaged site, actual clock and death indications.
Direction and the issued request are not assumed. -/
structure Waiting (p : Portal s A.M) (y : ℤ) (j : Bool) (a t : Time) : Prop where
  credit : ReadyCredit p A.h y a t
  deep : ∀ u, a+42*A.M.P.upper ≤ u → u ≤ t → delta < ((p.repair (A.h y u)).depth (!j)).val
  checks : ∀ u, a ≤ u → u ≤ t → guard A.M A.h y u true
  rear : ∀ u, a ≤ u → u ≤ t → observesRear (localView p A.h y u) (!j)
  openSide : ∀ u, a ≤ u → u ≤ t → ¬paired (repairCells (localView p A.h y u)) j
  safe : ∀ u, a+42*A.M.P.upper ≤ u → u ≤ t →
    let w := p.repair (A.h y u)
    w.healing.val < healSpan ∧ w.decaying = false ∧
    ¬(w.doomed = true ∧ s.U - 2*s.Q < w.age.val) ∧
    w.dying.self = false ∧ w.dying.side (!j) = false

def workingAt (A : Scene s S D) (x : ℤ) (r : Rims s) (a : Time) (i : ℕ) :=
  ∃ u, a ≤ u ∧ u ≤ rounds A a i ∧ member A (r.point A x i) u

def missingAt (A : Scene s S D) (x : ℤ) (r : Rims s) (a : Time) (i : ℕ) :=
  gap A (r.point A x (i+1)) (rounds A a i) (rounds A a (i+1))

structure Crossing (A : Scene s S D) (z : Issuer s A.M) (p : Portal s A.M)
    (x : ℤ) (r : Rims s) (a t : Time) : Prop where
  duration : rounds A a r.length ≤ t
  steady : Retained A x a t
  outside : ∀ i, i < s.Q → i < r.L ∨ r.R ≤ i → member A (baseAt A x i) a
  place : ∀ v, (p.repair v).addr = (A.F v).addr
  test : ∀ i, i < r.length → Zone A z (r.point A x (i+1))
    (armed A (preparedAt A a i)) (testedUntil A a i)
  clock : ∀ i, i < r.length → workingAt A x r a i → missingAt A x r a i →
    Waiting (A := A) p (r.point A x i) r.rightward (preparedAt A a i) (testedUntil A a i)
  rival : ∀ i, i < r.length → missingAt A x r a i →
    Rivals A p (r.point A x (i+1)) r.rightward (preparedAt A a i) (testedUntil A a i)

namespace Crossing
variable (c : Crossing A z p x r a t) (g : Fills A z p)
include c g

/-- The geometry supplies the correct inward or outward
donor, and the retained letter makes that donor available
throughout the attempted crossing. -/
theorem shoulder (i : ℕ) (h : i < r.length) (d : workingAt A x r a i)
    (m : missingAt A x r a i) :
    Shoulder p A.h (r.point A x i) (!r.rightward) (preparedAt A a i) (testedUntil A a i) := by
  have y := c.clock i h d m
  obtain ⟨b,ab,b₀,l⟩ := d
  have size : r.addr i < s.Q := by
    cases i
    · exact r.donor.1
    rename_i n
    exact (r.motion (Nat.lt_of_succ_lt h)).2.1.trans_le r.inside
  have k₀ : testedUntil A a i ≤ t := le_self_add.trans
    ((advance_clock A a i).symm.le.trans ((earlier A a (Nat.succ_le_of_lt h)).trans c.duration))
  have b₁ : b ≤ preparedAt A a i := b₀.trans le_self_add
  have use₀ := c.steady.stays _ size b ab (b₀.trans ((earlier A a h.le).trans c.duration)) l
  have ground := (c.test i h).ground
  refine ⟨y.credit,⟨ground.tests,ground.regular.right,ground.regular.finite,?_,y.checks⟩,y.deep,y.rear,?_,?_⟩
  · intro u v w
    have e := use₀ u (b₁.trans v) (w.trans k₀)
    exact (ground.letters (A.h (r.point A x i) u)
      (by rw [show (A.F (A.h (r.point A x i) u)).kind = .member from e]; simp [Kind.live])).1
  · rw [Bool.not_not]; exact y.openSide
  intro u guard₀ w
  have v := le_self_add.trans guard₀
  have e := use₀ u (b₁.trans v) (w.trans k₀)
  have k : (p.repair (A.h (r.point A x i) u)).kind = .member := by rw [g.kind]; exact e
  have addr : (p.repair (A.h (r.point A x i) u)).addr.val = r.addr i := by
    rw [c.place]
    exact c.steady.aligned _ size u (ab.trans (b₁.trans v)) (w.trans k₀) e
  have q := r.can_aim h _ addr k
  refine ⟨k,?_,q.1,y.safe _ guard₀ w⟩
  rw [Bool.not_not]
  exact q.2
end Crossing

end
end Gacs.Paper.Seventeen

