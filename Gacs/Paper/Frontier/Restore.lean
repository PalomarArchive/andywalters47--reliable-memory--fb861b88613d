module

public import Gacs.Paper.Frontier.Opening
public import Gacs.Paper.Frontier.Queries
public import Gacs.Paper.Frontier.RecoveryBand

/-! G → F. Put one §17.2 attempt on the exact history used by an overlap. No assumed transition tables. Separate the physical history inputs to each rule and the final lower clock check. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Seventeen
variable {p : Design} {d : ℝ}
abbrev Stage.pulse (j : Stage p d) (x : j.L.S) := (j.cell x).2.raise

structure Window (p : Design) (d : ℝ) where
  j : Stage p d
  e : Overlap j.r j.h
  k : Episode j.s

namespace Window
variable (z : Window p d)

abbrev r := z.k.rims
abbrev a := purged z.j.A z.k.island
abbrev b := settledAt z.j.A z.k.island z.r
abbrev t := sewnAt z.j.A z.k.island z.r

def removed :=
  ∀ i, z.r.L ≤ i → i < z.r.R → ¬Seventeen.member z.j.A (Seventeen.baseAt z.j.A z.e.left i) z.a

def oldEdges :=
  ∀ i, i+1 < z.j.s.Q → i+1 < z.r.L ∨ z.r.R ≤ i → joint z.j.A z.e.left z.a i

def warming :=
  ∀ i, z.r.L ≤ i → i < z.r.R → ∀ y, (y = Seventeen.baseAt z.j.A z.e.left i ∨
    ∃ k, y = Gap15.near z.j.A (Seventeen.baseAt z.j.A z.e.left i) k) → ∀ v,
    z.a < v+3*z.j.M.P.upper → v ≤ z.t → Fifteen.tested z.j.A ⟨y,v⟩ ∧ Fourteen.guard z.j.M z.j.h y v true

def ages :=
  ∀ i, z.r.L ≤ i → i < z.r.R → Seventeen.young z.j.A (Seventeen.baseAt z.j.A z.e.left i) z.a z.t

def retention :=
  ∀ i, i < z.j.s.Q → ∀ v, z.a ≤ v → v ≤ z.t → Seventeen.member z.j.A (Seventeen.baseAt z.j.A z.e.left i) v →
    ∀ u, v ≤ u → u ≤ z.t → Seventeen.member z.j.A (Seventeen.baseAt z.j.A z.e.left i) u

def addresses :=
  ∀ i, i < z.j.s.Q → ∀ u, z.a ≤ u → u ≤ z.t → Seventeen.member z.j.A (Seventeen.baseAt z.j.A z.e.left i) u →
    (z.j.A.F (z.j.h (Seventeen.baseAt z.j.A z.e.left i) u)).addr.val = (i:ℤ)

def shoulder :=
  ∀ i, i < z.j.s.Q → i < z.r.L ∨ z.r.R ≤ i → Seventeen.member z.j.A (Seventeen.baseAt z.j.A z.e.left i) z.a

def testSites :=
  ∀ i, i < z.r.length → ∀ y, |y-z.r.point z.j.A z.e.left (i+1)| ≤ 2*(z.j.M.B:ℤ) →
    ∀ u, armed z.j.A (preparedAt z.j.A z.a i) < u+3*z.j.M.P.upper → u ≤ testedUntil z.j.A z.a i →
      Fourteen.guard z.j.M z.j.h y u true

def rimChecks :=
  ∀ i, i < z.r.length → ∀ n, n < delta → ∀ u, rounds z.j.A z.a i ≤ u →
    u ≤ rounds z.j.A z.a (i+1) → Fourteen.guard z.j.M z.j.h
      (Seventeen.baseAt z.j.A z.e.left (z.r.behind i n)) u true

def testBirths :=
  ∀ i, i < z.r.length → ∀ y, |y-z.r.point z.j.A z.e.left (i+1)| < z.j.M.B →
    ∀ u, armed z.j.A (preparedAt z.j.A z.a i) < u → u ≤ testedUntil z.j.A z.a i →
      Ten.birth z.j.M.L z.j.h y u → sourced z.j.issuer z.j.h y u

def backing :=
  ∀ i, i < z.r.length → workingAt z.j.A z.e.left z.r z.a i → missingAt z.j.A z.e.left z.r z.a i →
    Backing z.j.portal z.j.h (z.r.point z.j.A z.e.left i) (!z.r.rightward)
      (preparedAt z.j.A z.a i) (testedUntil z.j.A z.a i)

/-- Bundle the end-credit bound with the ordinary depth backing.
Window.donors derives both from one retained row. -/
def paidBacking :=
  z.backing ∧ ∀ i, i < z.r.length → workingAt z.j.A z.e.left z.r z.a i →
    missingAt z.j.A z.e.left z.r z.a i →
    ReadyCredit z.j.portal z.j.h (z.r.point z.j.A z.e.left i)
      (preparedAt z.j.A z.a i) (testedUntil z.j.A z.a i)

def exposure :=
  ∀ i, i < z.r.length → workingAt z.j.A z.e.left z.r z.a i → missingAt z.j.A z.e.left z.r z.a i →
    ∀ u, rounds z.j.A z.a i ≤ u → u ≤ rounds z.j.A z.a (i+1) →
      ¬Thirteen.paired (Fourteen.repairCells (localView z.j.portal z.j.h (z.r.point z.j.A z.e.left i) u))
        z.r.rightward

def giver :=
  ∀ i, i < z.r.length → workingAt z.j.A z.e.left z.r z.a i → missingAt z.j.A z.e.left z.r z.a i →
    ∀ u, preparedAt z.j.A z.a i + 42*z.j.M.P.upper ≤ u → u ≤ testedUntil z.j.A z.a i →
      let w := z.j.portal.repair (z.j.h (z.r.point z.j.A z.e.left i) u)
      w.healing.val < healSpan ∧ w.decaying = false ∧
      ¬(w.doomed = true ∧ z.j.s.U - 2*z.j.s.Q < w.age.val) ∧
      w.dying.self = false ∧ w.dying.side (!z.r.rightward) = false

def rivalSource :=
  ∀ i, i < z.r.length → missingAt z.j.A z.e.left z.r z.a i →
    let x := z.r.point z.j.A z.e.left (i+1)
    let start := preparedAt z.j.A z.a i
    let stop := testedUntil z.j.A z.a i
    ∀ y, y = x ∨ Seventeen.strip x z.j.M.B z.r.rightward y → ∀ u, start ≤ u → u ≤ stop →
      awaiting z.j.portal (z.j.h y u) → validRival z.j.portal z.j.h y z.r.rightward u

def rivalPort :=
  ∀ i, i < z.r.length → missingAt z.j.A z.e.left z.r z.a i →
    let x := z.r.point z.j.A z.e.left (i+1)
    let start := preparedAt z.j.A z.a i
    let stop := testedUntil z.j.A z.a i
    ∀ u, start ≤ u → u ≤ stop → awaiting z.j.portal (z.j.h x u) →
      Seventeen.offer (localView z.j.portal z.j.h x u) z.r.rightward →
        (localView z.j.portal z.j.h x u).adjacent z.r.rightward = true

def rivalFree :=
  ∀ i, i < z.r.length → missingAt z.j.A z.e.left z.r z.a i →
    let x := z.r.point z.j.A z.e.left (i+1)
    let start := preparedAt z.j.A z.a i
    let stop := testedUntil z.j.A z.a i
    ∀ u, start ≤ u → u ≤ stop → awaiting z.j.portal (z.j.h x u) →
      ¬Seventeen.barred (localView z.j.portal z.j.h x u) (!z.r.rightward)

def rivalStrip :=
  ∀ i, i < z.r.length → missingAt z.j.A z.e.left z.r z.a i →
    let x := z.r.point z.j.A z.e.left (i+1)
    let start := preparedAt z.j.A z.a i
    let stop := testedUntil z.j.A z.a i
    ∀ y, Seventeen.strip x z.j.M.B z.r.rightward y → ∀ u, start ≤ u → u ≤ stop → ¬Seventeen.member z.j.A y u

def edgeClocks :=
  ∀ i, i+1 < z.j.s.Q → i+1 < z.r.L ∨ z.r.R ≤ i →
    ∀ v, z.a ≤ v → v ≤ z.t → edgeLog z.j.A z.j.pulse z.e.left z.a v i

def grantClocks :=
  ∀ i, i+1 < z.j.s.Q → ∀ u, u ≤ z.b → (received z.j.A (Seventeen.baseAt z.j.A z.e.left i) z.a u true ∨
    received z.j.A (Seventeen.baseAt z.j.A z.e.left (i+1)) z.a u false) →
      ∀ v, u ≤ v → v ≤ z.t → edgeLog z.j.A z.j.pulse z.e.left u v i

def meeting :=
  shoulders z.j.A z.j.pulse z.e.left z.r z.a z.b z.t

def elapsed :=
  z.e.old+z.j.M.P.upper ≤ z.t

def deadline :=
  z.t ≤ z.e.now

def cleanPast :=
  ∀ i, Nineteen.tested z.j.s z.e.left i → ∀ w ≤ z.t,
    z.t < w+Fifteen.splitT Fifteen.paidIsland z.j.s.high+z.j.M.P.upper → z.j.h i w ∉ z.j.L.L.bad

def latestGuard :=
  Gap15.viewed z.j.A z.e.left z.t

def uncut :=
  noCut z.j.s (stateRow z.j.r z.j.h z.e.left z.t)

/-- One clean candidate strip yields both the forward and the
rear guards. No separate assumptions about either observation. -/
theorem turns (g : z.cleanPast) : z.testSites ∧ z.rimChecks := by
  have band : RecoveryBand.band z.j.A z.e.left z.r z.k.island :=
    RecoveryBand.from_clean rfl g
  exact ⟨fun _ k _ h _ lo hi => RecoveryBand.forward band k h lo hi,
    fun _ k _ m _ lo hi => RecoveryBand.rear band k m lo hi⟩

/-- The very same wide guards certify the §10.16(d) source.
Visibility plus the actual controller forces an armed side, rather
than a potential calculated at an empty input. -/
theorem births (g : z.cleanPast) : z.testBirths := by
  intro i k y m u early late b
  have h : z.j.M.P.upper ≤ armed z.j.A (preparedAt z.j.A z.a i) := by
    exact le_trans (by simpa using
      (mul_le_mul_of_nonneg_right (show (1:Time) ≤ 79 by norm_num)
        (show 0 ≤ z.j.M.P.upper from zero_le)))
      (le_add_self (b := preparedAt z.j.A z.a i) (a := 79*z.j.M.P.upper))
  have range : |y-z.r.point z.j.A z.e.left (i+1)| ≤ 2*(z.j.M.B:ℤ) := by omega
  exact z.j.sourced_at (h.trans_lt early)
    ((z.turns g).1 i k y range u (early.trans_le le_self_add) late) b

/-- Translate the physical log on one successful window into
the exact recovery and timing inputs to exchange. This auxiliary recovery route includes the explicit forward guard. -/
theorem gather
    (hremoved : z.removed)
    (holdEdges : z.oldEdges)
    (hwarming : z.warming)
    (hages : z.ages)
    (hretention : z.retention)
    (haddresses : z.addresses)
    (hshoulder : z.shoulder)
    (hbacking : z.paidBacking)
    (hexposure : z.exposure)
    (hgiver : z.giver)
    (hrivalSource : z.rivalSource)
    (hrivalPort : z.rivalPort)
    (hrivalFree : z.rivalFree)
    (hrivalStrip : z.rivalStrip)
    (hedgeClocks : z.edgeClocks)
    (hgrantClocks : z.grantClocks)
    (hmeeting : z.meeting)
    (helapsed : z.elapsed)
    (hdeadline : z.deadline)
    (hcleanPast : z.cleanPast)
    (hahead : TailClean z.j.s z.j.L z.j.h z.e.left z.t)
    (hlatestGuard : z.latestGuard)
    (huncut : z.uncut) :
    AfterPurge z.j.A z.j.issuer z.j.portal z.j.pulse z.e.left z.r z.k.island ∧
    Usable z.j.r z.j.h z.j.c z.j.M z.e.left z.e.old z.t z.e.now := by
  have warm : 3*z.j.M.P.upper ≤ z.a := by
    change 3*z.j.M.P.upper ≤ z.k.island+5700*z.j.M.P.upper
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (3 : Time) ≤ 5700) zero_le)
      le_add_self
  refine ⟨⟨⟨z.j.ground,hremoved,holdEdges,fun i l u => ⟨warm,hwarming i l u⟩,hages⟩,
    ⟨le_self_add.trans le_self_add,⟨hretention,haddresses⟩,hshoulder,fun _ => rfl,
      ?_,?_,fun i f g => ⟨hrivalSource i f g,fun _ u a b c _ _ _ o => hrivalPort i f g u a b c o,hrivalFree i f g,hrivalStrip i f g⟩⟩,
    ⟨fun i l k => hedgeClocks i l k _ (le_self_add.trans (le_self_add.trans le_self_add)) le_rfl,
     fun i l u h k => hgrantClocks i l u h k _ (h.trans le_self_add) le_rfl⟩,hmeeting⟩,
    ⟨helapsed,hdeadline,hcleanPast,hahead,hlatestGuard,huncut⟩⟩
  · intro i l
    refine ⟨z.j.ground,Seventeen.sharp z.j.s,?_,(z.turns hcleanPast).1 i l,z.births hcleanPast i l⟩
    exact le_add_self.trans le_self_add
  intro i l u h
  have a := hbacking.1 i l u h
  refine ⟨hbacking.2 i l u h,fun b lo hi => a.deep z.j.writesFace lo hi,?_,?_,fun v lo hi => hexposure i l u h v (le_self_add.trans lo)
    (by rw [advance_clock];exact hi.trans le_self_add),hgiver i l u h⟩
  · obtain ⟨line,f,k⟩ := a.support
    have v := (k 0 (by decide)).1.checks
    rwa [f] at v
  obtain ⟨line,f,k⟩ := a.support
  intro time y v
  have q := (k 0 (by decide)).2 time y v
  rw [f] at q
  exact q.1.1

end Window

end
end Gacs.Paper.Frontier
