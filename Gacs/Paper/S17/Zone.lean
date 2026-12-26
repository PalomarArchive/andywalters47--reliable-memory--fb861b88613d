module

public import Gacs.Paper.S11.Charged
public import Gacs.Paper.S17.Pledge

/-! Lemma 17.2 → 20.2. Inputs at one missing address. A clean
two-body radius for tests on the column supplies the real windows
used by either donor and the obstruction. The physical upper
simulation must additionally identify issued births. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene tested Ground)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ}
    {j : Bool} {a b t : Time} {z : Issuer s A.M} {p : Portal s A.M}

structure Fills (A : Scene s S D) (z : Issuer s A.M) (p : Portal s A.M) : Prop where
  kind : ∀ v, (p.repair v).kind = (A.F v).kind
  /-- Required only at levels admitting a clean hole. The physical
  bottom has no such hole and its distinguished vacancy is bad. -/
  vacancy : ∀ v, ¬A.M.L.present v → v ∉ A.M.L.bad → A.M.L.vacancy.vac ∉ A.M.L.bad
  rule : vacantRule z.fields A.M
  act : accepts z p
  bids : FirstBids p
  /-- A caller which writes a member wish is bold. -/
  bold : ∀ w x v, Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B w x) v →
    (p.repair v).kind = .member → ∀ j, (p.repair v).wish j = .member → z.bold w x j = true
  own : ∀ v, (z.fields v).kind = (p.repair v).kind
  keep : keeps z
  /-- The bottom has no clean empty letter. -/
  full : s.n = 0 → A.M.L.vacancy.vac ∈ A.M.L.bad
  start : ∀ u v, ¬A.M.L.present u → A.M.L.present v →
    Ten.allowed A.M.L A.M.Tr u v →
    unused p v ∧ (p.station v).passive.val ≠ 1 ∧ ∀ i, cooldown z v i = creatingDelay

/-- The ratio of the deployed periods. -/
theorem sharp (s : Level) : 402*s.high ≤ 403*s.low := by
  unfold Level.high Level.low
  exact_mod_cast s.plan.lock_cost s.n

/-- The computation tests use real dates. An exceptional
upper birth needs the old Creating bit or the isolated germ
window, not just an existential potential. -/
structure Zone (A : Scene s S D) (z : Issuer s A.M) (x : ℤ) (a t : Time) : Prop where
  ground : Ground A
  ratio : 402*A.M.P.upper ≤ 403*A.M.P.lower
  early : 4*A.M.P.upper ≤ a
  check : ∀ y, |y-x| ≤ 2*(A.M.B:ℤ) → ∀ u, a < u+3*A.M.P.upper → u ≤ t →
    guard A.M A.h y u true
  sources : ∀ y, |y-x| < A.M.B → ∀ u, a < u → u ≤ t →
    Ten.birth A.M.L A.h y u → sourced z A.h y u

/-- The comparison inputs at the moving front. Only periods
when the target is missing a member are relevant. The
post-purge vacancy and valid rival checks concern the raw
physical bases, including misaligned sites. -/
structure Chance (A : Scene s S D) (p : Portal s A.M) (x : ℤ) (j : Bool) (a t : Time) : Prop where
  missing : (A.F (A.h x a)).kind ≠ .member
  donate : ∀ u, a < u+A.M.P.upper → u ≤ t → (A.F (A.h x u)).kind ≠ .member →
    complete p (A.h (giver A.M x j) u) (!j)
  rival : ∀ y, y = x ∨ strip x A.M.B j y → ∀ u, a < u+A.M.P.upper → u ≤ t →
    awaiting p (A.h y u) → validRival p A.h y j u
  other : j = true → ∀ u, a ≤ u → u ≤ t → awaiting p (A.h x u) →
    (p.repair (A.h x u)).kind = .latent → complete p (A.h (giver A.M x j) u) (!j) →
    A.M.L.fits (A.h x u) (A.h (giver A.M x j) u) →
    offer (localView p A.h x u) j → (localView p A.h x u).adjacent j = true
  free : ∀ u, a < u+A.M.P.upper → u ≤ t → awaiting p (A.h x u) → ¬barred (localView p A.h x u) (!j)
  weak : ∀ y, strip x A.M.B j y → ∀ u, a ≤ u → u ≤ t →
    (A.F (A.h y u)).kind ≠ .member

/-- Every possible blocking position lies strictly inside
one body width. -/
theorem strip_radius {B : ℕ} (m : strip x B j y) : |y-x| < B := by
  cases j <;> simp [strip,abs_lt] at m ⊢ <;> omega

namespace Zone
variable (r : Zone A z x a t)
include r

/-- All tested observations in the warm part of the zone
occur after the initial upper period. -/
theorem prior (l : |y-x| ≤ 2*(A.M.B:ℤ)) (g : a < b+3*A.M.P.upper) (k : b ≤ t) :
    tested A ⟨y,b⟩ ∧ guard A.M A.h y b true := by
  have eq : A.M.P.upper+3*A.M.P.upper = 4*A.M.P.upper := by ring
  have h₀ := lt_of_add_lt_add_right (eq.trans_lt (r.early.trans_lt g))
  have h₁ := r.check y l b g k
  exact ⟨⟨fun _ q => (h₀.not_ge q).elim,fun _ => h₁⟩,h₁⟩

/-- A direct check for the target, the donor or either
candidate across the obstruction, after the start. -/
theorem during (l : |y-x| ≤ 2*(A.M.B:ℤ)) (g : a ≤ b) (k : b ≤ t) :
    guard A.M A.h y b true :=
  r.check _ l _ (g.trans_lt (lt_add_of_pos_right _
    (by have := A.M.P.pos.trans_le A.M.P.ordered; positivity))) k

/-- The entire two-site support required at installation. -/
theorem supports : FrontTests A x a t := by
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans r.early,?_⟩
  rintro y (rfl|⟨i,rfl⟩) v
  · exact r.prior (by simp)
  exact r.prior (by cases i <;> simp [Gap15.near,Ten.shift] <;> omega)

/-- Actual physical births load the service registers by
the legal computation test, including cases where the old
letter was hidden or the date coincides with another birth. -/
theorem load (f : Fills A z p) (l : |y-x| ≤ 2*(A.M.B:ℤ))
    (g : a < b) (k : b ≤ t) (m : Ten.birth A.M.L A.h y b) :
    unused p (A.h y b) ∧ (p.station (A.h y b)).passive.val ≠ 1 ∧
      ∀ i, cooldown z (A.h y b) i = creatingDelay := by
  obtain ⟨u,e,q⟩ := Fifteen.valid_birth A r.ground.tests
    (r.prior l (g.trans_le le_self_add) k).1 m
  obtain ⟨v,d,o⟩ := m.2
  exact f.start u _ (by rwa [left_unique e d]) m.1 q
end Zone

end
end Gacs.Paper.Seventeen
