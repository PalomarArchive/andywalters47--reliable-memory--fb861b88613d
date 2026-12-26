module

public import Strong32.Explain
public import Cont32.Lasting

/-! Theorem 3.2 with one fixed rate matrix, step 8. What §21 gives on a ground, read path by path:
for every place there is an event of small cost off which a wrong letter is struck by damage nearby. -/

@[expose] public section

namespace Strong32
open MeasureTheory Cont32 Gacs.Paper Gacs.Paper.SelfOrg Gacs.Paper.Eleven Gacs.Paper.Frontier
open Gacs.Strong (Word line)
open scoped Classical
noncomputable section

/-- Off events Y whose cost is a power of the time, wrong letters are struck. -/
def Strikes (G : Ground) (b : Bottom) (c : ℝ) : Prop :=
  ∀ (s : Word 1) (ε : ℝ), 0 < ε → ε ≤ (limit c b.plan)^2 →
  ∀ P : Seven.Wide.Noise (G.raw b.q), G.near b.tr P ε →
    ∀ μ : Measure (Seven.Paths (G.raw b.q)), Gacs.Strong.Rectangles line P.table (G.init (b.init s)) P.rate μ →
      ∃ Y : ℕ → ℤ → Set (Moved.Gacs.Paper.SelfOrg.Sample G b),
        (∀ t x, 0 < t → μ.real (Y t x)ᶜ ≤ ((t:ℝ)/G.up)^(-c)) ∧
        ∀ᵐ w ∂μ, ∀ t x, 0 < t → w ∈ Y t x → w ∈ Moved.Gacs.Paper.SelfOrg.wrong G b s x t → Struck G b w x t

theorem blockStrikes (G : Ground) (grow : Carried.Gacs.Paper.Race.BlockGrowth G) (origin : Carried.Gacs.Paper.Race.OriginTrace G) (a : Goal)
    (fine : Moved.Gacs.Paper.SelfOrg.Fine G (Assembly.receiver.design a).base.plan) :
    Strikes G (Assembly.receiver.design a).base a.val := by
  have margins := Assembly.receiver.margins a
  intro s ε e small P near μ r
  obtain ⟨qp,qu,amount,_⟩ := startupExit a.val (Assembly.receiver.design a).base.plan a.property margins.ready ε e small
  have l := (limit_bounds a.val (Assembly.receiver.design a).base.plan).2.1
  let trial : Moved.Gacs.Paper.SelfOrg.Trial G (Assembly.receiver.design a).base a.val :=
    ⟨s,limit a.val (Assembly.receiver.design a).base.plan,l,le_rfl,_,qp,qu,P,G.near_mono near amount.ge,fine,μ,r⟩
  have phys := Carried.Gacs.Paper.Base.physical G Race.base a trial
  have direct := Carried.Gacs.Paper.Base.localTransport G Race.base a trial
  have dev := Carried.Gacs.Paper.Race.blockDevelopment G grow origin a trial
  let u := Carried.Gacs.Paper.Nineteen.scheme G (Assembly.receiver.design a).qread
  have z := Carried.Gacs.Paper.Twenty.copies_present G _ _ trial phys
  have clean := Carried.Gacs.Paper.Twenty.clean G _ _ trial (Carried.Gacs.Paper.Installation.uniformAt G Assembly.receiver a) phys
  have sources := Carried.Gacs.Paper.SelfOrg.copies_pay G u trial z.1
  have fund := Carried.Gacs.Paper.SelfOrg.funded G u trial clean sources
  have pres := Carried.Gacs.Paper.SelfOrg.both_laws G u trial direct z.2
  have cost := Carried.Gacs.Paper.Lift21.paidTransfer G trial u margins.ready fund
    (Carried.Gacs.Paper.Lift21.paidTrails G trial u margins direct fund sources dev)
  have org := Carried.Gacs.Paper.Lift21.organization G trial _ a.property margins.ready cost
  have color := Carried.Gacs.Paper.SelfOrg.coloring G u trial fund pres
  let n (t : ℕ) : ℕ := if h : 0 < t then (Carried.Gacs.Paper.SelfOrg.cutoff G (Assembly.receiver.design a).base.plan t h).choose else 0
  have cut (t : ℕ) (h : 0 < t) : Carried.Gacs.Paper.SelfOrg.Cutoff G (Assembly.receiver.design a).base.plan (n t) t := by
    simp only [n,dif_pos h]
    exact (Carried.Gacs.Paper.SelfOrg.cutoff G (Assembly.receiver.design a).base.plan t h).choose_spec
  refine ⟨fun t x => Carried.Gacs.Paper.SelfOrg.Y G trial (Carried.Gacs.Paper.SelfOrg.shown G u) (n t) x,fun t x h => ?_,?_⟩
  · have T := Carried.Gacs.Paper.SelfOrg.four G trial (Carried.Gacs.Paper.SelfOrg.shown G u) x org color (cut t h)
    exact T.cover.trans (Moved.Gacs.Paper.SelfOrg.color_power G _ _ _ a.property margins.ready (cut t h)).le
  · filter_upwards [color] with w k t x h y bad
    exact struck trial _ margins.ready.funds (cut t h) k y bad

end
end Strong32
#print axioms Strong32.blockStrikes
