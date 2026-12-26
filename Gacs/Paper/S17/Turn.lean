module

public import Gacs.Paper.S17.Advert

/-! Lemma 17.2 → 20.2. One scheduled service interval on
a recovering front. Conditions behind the advancing edge need
only hold until the requested position has a member. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {j : Bool} {a b t : Time} {z : Issuer s A.M} {p : Portal s A.M}
    {f : Gap15.Fields A}

def member (A : Scene s S D) (x : ℤ) (u : Time) := (A.F (A.h x u)).kind = .member
def gap (A : Scene s S D) (x : ℤ) (a t : Time) := ∀ u, a ≤ u → u ≤ t → ¬member A x u
def armed (A : Scene s S D) (a : Time) := a+79*A.M.P.upper
def stepEnd (A : Scene s S D) (a : Time) := a+1902*A.M.P.upper

/-- The opposite side can win at the same aligned site.
Weakness concerns physical bases in the open strip only. -/
structure Rivals (A : Scene s S D) (p : Portal s A.M) (x : ℤ) (j : Bool)
    (a t : Time) : Prop where
  sound : ∀ y, y = x ∨ strip x A.M.B j y → ∀ u, a ≤ u → u ≤ t →
    awaiting p (A.h y u) → validRival p A.h y j u
  other : j = true → ∀ u, a ≤ u → u ≤ t → awaiting p (A.h x u) →
    (p.repair (A.h x u)).kind = .latent → complete p (A.h (giver A.M x j) u) (!j) →
    A.M.L.fits (A.h x u) (A.h (giver A.M x j) u) →
    offer (localView p A.h x u) j → (localView p A.h x u).adjacent j = true
  free : ∀ u, a ≤ u → u ≤ t → awaiting p (A.h x u) → ¬barred (localView p A.h x u) (!j)
  weak : ∀ y, strip x A.M.B j y → ∀ u, a ≤ u → u ≤ t → ¬member A y u

structure FrontInputs (A : Scene s S D) (z : Issuer s A.M) (p : Portal s A.M)
    (x : ℤ) (j : Bool) (a : Time) : Prop where
  tests : Zone A z x (armed A a) (stepEnd A a)
  shoulder : Shoulder p A.h (giver A.M x j) (!j) a (stepEnd A a)
  opposition : Rivals A p x j a (stepEnd A a)

namespace FrontInputs
variable (r : FrontInputs A z p x j a) (g : Fills A z p) (w : WritesFace p)
include r g w

/-- Service begins with the donor already advertising to
the recipient, even if the first observation contributing
to it was earlier than that service date. -/
theorem opportunity (l : gap A x a (stepEnd A a)) :
    Chance A p x j (armed A a) (stepEnd A a) := by
  have e : stepEnd A a = armed A a + 1823*A.M.P.upper := by unfold stepEnd armed; ring
  have d : ∀ u, armed A a < u+A.M.P.upper → a+78*A.M.P.upper ≤ u := by
    intro u k
    refine le_of_add_le_add_right (le_trans ?_ k.le)
    rw [show a+78*A.M.P.upper+A.M.P.upper = a+79*A.M.P.upper by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) a
  refine ⟨l _ le_self_add (le_self_add.trans_eq e.symm),?_,
    fun _ i _ k => r.opposition.sound _ i _ (le_self_add.trans (d _ k)),
    fun e _ i => r.opposition.other e _ (le_self_add.trans i),
    fun _ i => r.opposition.free _ (le_self_add.trans (d _ i)),
    fun _ k _ i => r.opposition.weak _ k _ (le_self_add.trans i)⟩
  intro u k q _
  exact r.shoulder.offers w (d _ k) q (fun v m => r.tests.ground.letters v
    (by rw [g.kind] at m; simp [m,Kind.live]))
end FrontInputs

/-- One turn produces a member by its deadline, charging
79 initial and 1823 application periods. No service assumptions
are needed after an earlier completion by either donor. -/
theorem turn (P : Protocol f) (g : Fills A z p) (w : WritesFace p)
    (setup : gap A x a (stepEnd A a) → FrontInputs A z p x j a) :
    ∃ b, a ≤ b ∧ b ≤ stepEnd A a ∧ member A x b := by
  by_contra! n
  have r := setup n
  have d := r.opportunity g w n
  obtain ⟨b,k,l,_,q,_⟩ := d.advance r.tests g P (by unfold armed stepEnd; exact le_of_eq (by ring))
  exact n b (le_self_add.trans k.le) l q

end
end Gacs.Paper.Seventeen
