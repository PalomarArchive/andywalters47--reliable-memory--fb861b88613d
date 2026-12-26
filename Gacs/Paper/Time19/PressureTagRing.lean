module

public import Gacs.Paper.Time19.PressureStartTag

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

variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}

theorem previousKind (step : Follows i d) (old : i.center.2.kind ≠ .vac) (on : d.kind = .germ) :
    i.center.2.kind = .germ ∨ i.center.2.kind = .latent := by
  by_cases dormant : i.center.2.kind = .latent
  · exact .inr dormant
  have live : d.kind.live := by rw [on];decide
  have eq := step.kind.symm.trans on
  rcases (step.survivor ⟨old,dormant⟩ live).2 with ⟨-,prev⟩|⟨_,_,prev⟩
  · rw [prev] at eq; exact .inl eq
  rw [prev] at eq
  exact Kind.noConfusion eq

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c : ℤ} {q t : Time}
  {a : Address j.s}

def tagRing (j : Stage p δ) (c : ℤ) (q : Time) :=
  ∀ z : Address j.s, (col j c z.val q).core.val.addr = z → (col j c z.val q).kind = .germ →
    proper (col j c z.val q)

theorem tagRing.step (h : tagRing j c q) (on : j.present (body j c a.val) q)
    (step : Follows (atCol j c a.val q) (col j c a.val t))
    (live : (col j c a.val t).kind = .germ)
    (addr : (col j c a.val t).core.val.addr = a) : proper (col j c a.val t) := by
  let v := atCol j c a.val q
  have next (r : Bool) (see : v.adjacent r = true) (germ : (v.side r).2.kind = .germ)
      (place : (v.side r).2.core.val.addr.val = (col j c a.val t).core.val.addr.val + sign r) :
      proper (v.side r).2 := by
    rw [addr] at place
    have eq := sameRootSide (j:=j) (c:=c) (i:=a) (q:=q) (r:=r) see place
    change col j c (v.side r).2.core.val.addr.val q = (v.side r).2 at eq
    have back := h (v.side r).2.core.val.addr (by rw [eq])
    rw [eq] at back
    exact back germ
  rcases previousKind step ((p.present _ _).mp on) live with old|born
  · have same := (captured step old live).1
    apply properStep step old live (h a (same.symm.trans addr) old)
    intro r see germ place
    exact (next r see germ (by rw [same];exact place)).2.2.2
  exact properBirth step born live next

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
