module

public import Gacs.Paper.Frontier.ReachQuick
public import Gacs.Paper.Frontier.OpeningTrace

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue

/-- Before the first fixed observation an occupied upper cell in the
inner guard is dormant or a centre germ. Its age is paid for by its own
clock and no live wish has been advertised. -/
def Quiet {s : Level} (z : Control.D s) (k : ℕ) :=
  z.kind.live → (z.kind = .germ ∧ z.core.val.addr.val = center s ∧
    z.core.val.age.val ≤ k ∧ ∀ b, z.repair.wish b = .latent)

def QuietGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Rise p δ),
    let j : Stage p δ := ⟨r.m,r.n+1,r.w,r.localInput.init,r.localInput.next⟩
    2*SelfOrg.cost ≤ p.plan.R → j.startBirth →
    ∀ y, |y-r.x| ≤ 2400 * Lift21.big p.plan r.n →
    ∀ t : Time, t ≤ start p.plan (r.n+1) → j.present y t → Quiet (j.data y t) 3000

/-- An actual upper observation in the new core has the initial colour
and cannot already display a colony. The only external colour input
below is the initial one-hole strip in Rise.localInput. -/
def HueClaim {p : Design} {δ : ℝ} (r : Rise p δ) :=
  ∀ y, Lift21.inK p.plan r.n r.x y → ∀ v t d, across p.plan (r.n+1) y v →
    recent p.plan (r.n+1) (start p.plan (r.n+1)) t →
    see (shown p.orbit) (r.n+1) r.w v t = some d →
      d.color = r.m.msg ∧ d.colony = false

def RootGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Rise p δ), 2*SelfOrg.cost ≤ p.plan.R → HueClaim r →
    let z := OpeningCut.padded r
    ∀ y, Lift21.inK p.plan r.n r.x y → ∀ v t d, across p.plan (r.n+1) y v →
      recent p.plan (r.n+1) (start p.plan (r.n+1)) t →
      see (shown p.orbit) (r.n+1) r.w v t = some d →
      ∃ k, Lift21.Trace p.orbit r.w r.n r.x z.lo z.hi k v t d ∧
        (d.colony = true → Eleven.Q p.plan.R (r.n+1) ≤ k)

end FirstHue

end
end Gacs.Paper.Frontier
