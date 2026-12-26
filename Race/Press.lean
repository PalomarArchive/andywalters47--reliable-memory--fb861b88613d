module

public import Race.Calm

/-! §§13.2, 14.3, 14.16. What can charge a growing germ. Among cells which post only germ orders, with
both its edges supported or covered, and before its own residence runs out, a germ is charged by a
rival and by nothing else. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {s : Level}

/-- The two edges of the cell are supported by a sibling or need none, and no part of its own arm is missing. -/
def edged (i : Input (Control.S s)) : Prop :=
  ∀ q, Seventeen.supportsAt (cells i) q ∨ covered (cells i).center q ∧ ¬severed i q

/-- The neighbours toward the cell post a germ order or none. -/
def quietPorts (i : Input (Control.S s)) : Prop :=
  ∀ q, (i.side q).2.sprout.wish (!q) = .latent ∨ (i.side q).2.sprout.wish (!q) = .germ

theorem charged_rival {i : Input (Control.S s)} (old : i.center.2.kind = .germ) (edge : edged i)
    (quiet : quietPorts i) (young : ¬i.center.2.expired) (h : charged i) : rival i := by
  have wish (q : Bool) (k : Kind) (e : (i.side q).2.sprout.wish (!q) = k)
      (a : k ≠ .latent) (b : k ≠ .germ) : False :=
    (quiet q).elim (fun z => a (e.symm.trans z)) fun z => b (e.symm.trans z)
  rcases h with h|h|h|h|h|h|h
  · rcases h.2 with ⟨q,o⟩|w
    · exact (wish q .member o.2.1 (by decide) (by decide)).elim
    · obtain ⟨D,g⟩ := armWait_arm i w
      exact Kind.noConfusion (old.symm.trans g)
  · exact h
  · obtain ⟨q,a,b,_⟩ := h
    exact False.elim ((edge q).elim a fun k => b.elim (fun n => n k.1) k.2)
  · obtain ⟨_,q,_,a,b⟩ := h
    exact ((edge q).elim (fun k => a k.1) fun k => b k.1).elim
  · obtain ⟨_,q,g,due⟩ := h
    exact (wish q (Fourteen.ext g (!q)) due.1.2.2.2.1 (by cases g <;> cases q <;> decide)
      (by cases g <;> cases q <;> decide)).elim
  · obtain ⟨⟨q,k⟩,_⟩ := h
    exact Kind.noConfusion (old.symm.trans k)
  · exact (young h).elim

/-- No rival stands on a side whose cell does not beat this one by the rule of p.137. -/
theorem no_rival {i : Input (Control.S s)} (weak : ∀ q, ¬challengedHere (sprouts i) q) : ¬rival i :=
  fun ⟨q,h,_⟩ => weak q h

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.charged_rival
