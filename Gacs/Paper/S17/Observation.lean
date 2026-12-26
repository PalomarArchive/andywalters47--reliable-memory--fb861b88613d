module

public import Gacs.Paper.S17.WindowLine
public import Gacs.Paper.S17.GermCut

/-! 17.2 → 19.5. Each physical opening uses the same dates, including a missing center. A younger germ cannot satisfy the member crossing test. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

/-- Last look at the full front, before the shoulder allowance. -/
def frontBy := rounds z.j.A z.a z.r.length

/-- Latest time for deciding whether an actual entry used the edge. -/
def readyBy := z.frontBy + 2772*z.j.M.P.upper

/-- The row inspected by the candidate argument. -/
def joinedBy := z.readyBy + 160*z.j.M.P.upper

/-- The complete calendar fits the common 100000 upper period allowance. -/
theorem end_limit :
    z.joinedBy ≤ z.k.island+100000*z.j.M.P.upper :=
  healing_budget z.j.A z.k.island z.r

/-- One scheduled service at each missing address through the last. -/
theorem ordinary_budget : rounds z.j.A z.a z.r.length ≤ z.frontBy := le_rfl

/-- The candidate consumes the usual lookback on the one
physical row selected by the calendar. -/
def recoveryPast :=
  ∀ i, Nineteen.tested z.j.s z.e.left i → ∀ w ≤ z.joinedBy,
    z.joinedBy < w+Fifteen.splitT Fifteen.paidIsland z.j.s.high+z.j.M.P.upper →
      z.j.h i w ∉ z.j.L.L.bad

def youngThrough :=
  ∀ i, z.r.L ≤ i → i < z.r.R →
    Seventeen.young z.j.A (Seventeen.baseAt z.j.A z.e.left i) z.a z.readyBy

def keptThrough :=
  ∀ i, i < z.j.s.Q → ∀ v, z.a ≤ v → v ≤ z.readyBy →
    Seventeen.member z.j.A (Seventeen.baseAt z.j.A z.e.left i) v →
    ∀ u, v ≤ u → u ≤ z.readyBy → Seventeen.member z.j.A (Seventeen.baseAt z.j.A z.e.left i) u

def addressesThrough :=
  ∀ i, i < z.j.s.Q → ∀ u, z.a ≤ u → u ≤ z.readyBy →
    Seventeen.member z.j.A (Seventeen.baseAt z.j.A z.e.left i) u →
    (Seventeen.row z.j.A z.e.left u i).addr.val = (i:ℤ)

def edgeRead :=
  ∀ i, i+1 < z.j.s.Q → i+1 < z.r.L ∨ z.r.R ≤ i →
    ∀ v, z.a ≤ v → (v ≤ z.readyBy ∨ v = z.joinedBy) →
      edgeLog z.j.A z.j.pulse z.e.left z.a v i

def grantRead :=
  ∀ i, i+1 < z.j.s.Q → ∀ u, u ≤ z.readyBy →
    (received z.j.A (Seventeen.baseAt z.j.A z.e.left i) z.a u true ∨
     received z.j.A (Seventeen.baseAt z.j.A z.e.left (i+1)) z.a u false) →
    ∀ v, u ≤ v → (v ≤ z.readyBy ∨ v = z.joinedBy) →
      edgeLog z.j.A z.j.pulse z.e.left u v i

def shoulderCheck :=
  shoulders z.j.A z.j.pulse z.e.left z.r z.a z.readyBy z.joinedBy

def recoveryElapsed := z.e.old+z.j.M.P.upper ≤ z.joinedBy
def recoveryDeadline := z.joinedBy ≤ z.e.now
def recoveryView := Gap15.viewed z.j.A z.e.left z.joinedBy
def recoveryPeriod := noCut z.j.s (stateRow z.j.r z.j.h z.e.left z.joinedBy)

/-- Exactly the trials at which a genuine missing address
might have needed priority over competing offers. -/
def trial (i : ℕ) (u : Time) :=
  i < z.r.length ∧ missingAt z.j.A z.e.left z.r z.a i ∧ u = preparedAt z.j.A z.a i

def sourceCheck :=
  ∀ i v, z.trial i v →
    let x := z.r.point z.j.A z.e.left (i+1)
    ∀ y, y = x ∨ Seventeen.strip x z.j.M.B z.r.rightward y →
    ∀ u, v ≤ u → u ≤ stepEnd z.j.A v →
    awaiting z.j.portal (z.j.h y u) → validRival z.j.portal z.j.h y z.r.rightward u

def portCheck :=
  ∀ i v, z.trial i v →
    let x := z.r.point z.j.A z.e.left (i+1)
    ∀ u, v ≤ u → u ≤ stepEnd z.j.A v → awaiting z.j.portal (z.j.h x u) →
      Seventeen.offer (localView z.j.portal z.j.h x u) z.r.rightward →
        (localView z.j.portal z.j.h x u).adjacent z.r.rightward = true

def freeCheck :=
  ∀ i v, z.trial i v →
    let x := z.r.point z.j.A z.e.left (i+1)
    ∀ u, v ≤ u → u ≤ stepEnd z.j.A v → awaiting z.j.portal (z.j.h x u) →
      ¬barred (localView z.j.portal z.j.h x u) (!z.r.rightward)

def stripCheck :=
  ∀ i v, z.trial i v →
    let x := z.r.point z.j.A z.e.left (i+1)
    ∀ y, Seventeen.strip x z.j.M.B z.r.rightward y →
    ∀ u, v ≤ u → u ≤ stepEnd z.j.A v → ¬Seventeen.member z.j.A y u

/-- A trial receives exactly the observations needed to run
the opposed-arm argument on the original controller. -/
theorem opposition (source : z.sourceCheck) (port : z.portCheck) (free : z.freeCheck) (strip : z.stripCheck)
    {i : ℕ} {u : Time} (tr : z.trial i u) :
    Rivals z.j.A z.j.portal (z.r.point z.j.A z.e.left (i+1)) z.r.rightward
      u (stepEnd z.j.A u) :=
  ⟨source i u tr,fun _ v a b c _ _ _ o => port i u tr v a b c o,free i u tr,strip i u tr⟩

end Window
end
end Gacs.Paper.Frontier
