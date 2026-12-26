module

public import Gacs.Paper.Time19.PressureBelt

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

theorem localAge (init : j.startBirth) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (paid : t ≤ byFinish p.plan j.n + 3*j.s.high) (early : below j.s t)
    (belt : between j x y) (on : (j.data y t).kind.live) :
    (j.data y t).core.val.age.val < j.s.compute := by
  let i := (j.data y t).core.val.addr
  have h := guardAges _ _ j x _ i t init loc (belt.housed i) paid early
    (by rw [col,own])
  rw [col,own] at h
  exact h.early early on

def pureAt (j : Stage p δ) (c : ℤ) (q : Time) :=
  ∀ z : Address j.s, (col j c z.val q).core.val.addr = z → (col j c z.val q).kind.live →
    (col j c z.val q).kind = .germ

theorem pureAt.step (h : pureAt j c q)
    (young : (col j c i.val q).kind.live → (col j c i.val q).core.val.age.val < j.s.compute)
    (on : j.present (body j c i.val) q)
    (step : Follows (atCol j c i.val q) (col j c i.val t))
    (live : (col j c i.val t).kind.live)
    (addr : (col j c i.val t).core.val.addr = i) : (col j c i.val t).kind = .germ := by
  rcases sourceOf step ((p.present _ _).mp on) live with
    ⟨_,germ⟩|⟨_,was,age⟩|⟨alive,same,_,kind⟩|⟨r,see,alive,pos,_,copy⟩
  · exact germ
  · have e := young was
    change (col j c i.val q).core.val.age.val = j.s.U - 1 at age
    have := stages j.s
    omega
  · exact kind.trans (h i (same.symm.trans addr) alive)
  rw [addr] at pos
  apply copy
  have eq := sameRootSide see pos
  have old := h ((atCol j c i.val q).side r).2.core.val.addr (by rw [eq])
  rw [eq] at old
  exact old alive
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
