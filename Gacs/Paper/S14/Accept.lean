module

public import Gacs.Paper.S14.Sprouting

/-! Algorithms 14.14 and 14.16, including both
comparisons in the germ target case and the different
test on a latent target. The action is the call
for one of the two iterations of the for. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Sprout s)) (r : Time) (j : Bool)

def eligible :=
  gPassive u.center r ∧ gFit j u.center (u.side j) ∧
    gLess j u.center (u.side j) ∧ gLess j (u.side (!j)) (u.side j)

def challenged :=
  u.center.kind.strength ≤ Kind.germ.strength ∧
    (u.side j).wish (!j) = .germ ∧
    (u.center.kind = .latent ∨ (u.center.kind = .germ ∧ eligible u r j))

def germResponse :=
  if challenged u r j then adapt (onActors u) j else .none

/-- Live targets can be attacked only if they
are germs, and then only if both comparisons pass,
the colors fit, and the exposure is early enough.
The attacking cell must also have actually set its
creation bit and be free of its own death mark. -/
theorem germ_die (l : u.center.kind.live) :
    germResponse u r j = .die ↔
      u.center.kind = .germ ∧ (u.side j).wish (!j) = .germ ∧
      eligible u r j ∧ permit (onActors u) j := by
  have h : adapt (onActors u) j = .die ↔ permit (onActors u) j := by
    by_cases h : permit (onActors u) j <;>
      simp [adapt,h,show (onActors u).center.kind = u.center.kind by rfl,l.1,l.2]
  rw [germResponse]
  by_cases k : u.center.kind = .germ <;> simp [challenged,k,l.2]
  split <;> simp_all

/-- At a latent target a germ proposal bypasses
both size comparisons and the fit test. It still
needs Adapt permission and adjacency for animation. -/
theorem germ_animate :
    germResponse u r j = .animate ↔
      u.center.kind = .latent ∧ (u.side j).wish (!j) = .germ ∧
      permit (onActors u) j ∧ u.adjacent j := by
  have a := animate_iff (onActors u) j
  change _ ↔ _ ∧ u.center.kind = .latent ∧ u.adjacent j at a
  unfold germResponse
  by_cases z : u.center.kind = .latent
  · simp [challenged,z,Kind.strength]
    split <;> simp_all
  · split <;> simp [a,z]

/-- Even on a favorable comparison, the literal
14.16 caller cannot do anything after an attacker's
current 14.5 reset on the side of the target. -/
theorem reset_conflict (v : Input (Actor s)) (a : v.adjacent (!j))
    (c : (u.side j).creating (!j) = (create v).creating (!j)) :
    germResponse u r j = .none := by
  simp [germResponse,after_reset j v (onActors u) a c]

/-- Against a live germ, either possibility of
calling Die excludes the other. Here the second
G-less test compares all the way across the target. -/
theorem single_germ_attack (l : u.center.kind.live) :
    ¬(germResponse u r j = .die ∧ germResponse u r (!j) = .die) := by
  rw [germ_die u r j l,germ_die u r (!j) l]
  rintro ⟨h,k⟩
  exact no_mutual j (u.side (!j)) (u.side j)
    ⟨h.2.2.1.2.2.2,by simpa using k.2.2.1.2.2.2⟩

end
end Gacs.Paper.Fourteen
