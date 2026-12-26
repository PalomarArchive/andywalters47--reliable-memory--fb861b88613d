module

public import Gacs.Paper.Gap15.RimReset

/-! §20.2. The last reset into the next period precedes a threatened new Compute by the time needed to advance from zero. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost
open FinishSpan
variable {j : Stage p e}
namespace LiveWindow
variable (h : LiveWindow j o a b t k)

include h

theorem lastReset (alarm : Alarm j o b t) :
    ∃ v ∈ Set.Icc b t,
    (∀ w ∈ Set.Icc v t, ∀ i < j.s.Q, lowAt j o w i) ∧
    ∃ i < j.s.Q, (stateRow j.r j.h o v i).age.val = 0 := by
  let P (r : Time) := ∀ w ∈ Set.Icc r t, ∀ i < j.s.Q, lowAt j o w i
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have early : ¬P b := fun g => h.startOld on (g b ⟨le_rfl,h.span⟩ 0 on)
  have late : P t := by
    intro w d i g
    have eq := le_antisymm d.1 d.2
    rw [←eq]
    exact (alarm.close i g).2
  have stable : ∀ u v, b ≤ u → u ≤ v → v ≤ t → ⌊u⌋₊ = ⌊v⌋₊ → P v → P u := by
    intro u v _ _ d e next w h i g
    rcases le_total v w with l|l
    · exact next w ⟨l,h.2⟩ i g
    have eq : ⌊w⌋₊ = ⌊v⌋₊ := le_antisymm (Nat.floor_mono l)
      (e.ge.trans (Nat.floor_mono h.1))
    exact (sameLow eq).mpr (next v ⟨le_rfl,d⟩ i g)
  obtain ⟨u,v,bu,d,vt,p,wait⟩ := entry early late h.span stable
  refine ⟨v,⟨bu.trans d.1.le,vt⟩,p,?_⟩
  have no : ¬P u := wait u ⟨bu,d.1⟩
  unfold P at no
  push Not at no
  obtain ⟨w,hw,i,g,f⟩ := no
  have lt : w < v := lt_of_not_ge (fun z => f (p w ⟨z,hw.2⟩ i g))
  have old := mt (sameLow (j:=j) (o:=o) (n:=i) (d.2 w ⟨hw.1,lt⟩)).mpr f
  exact ⟨i,g,(h.reset g bu d vt old (p _ ⟨le_rfl,vt⟩ i g)).2⟩

theorem lag (room : 400000000 ≤ j.s.plan.R) (alarm : Alarm j o b t)
    (date : v ∈ Set.Icc b t) (on : n < j.s.Q) (zero : atPitch j o v n = 0) :
    v+(allowance j.s:Time)*j.s.high < t := by
  by_contra! soon
  have drift := j.edge_drift (h.run n on date.1 date.2 le_rfl) soon (k:=0) (.inl zero.le)
  change edgeAge (s:=j.s) _ (stateRow j.r j.h o t n).age at drift
  obtain ⟨low,upper⟩ := alarm.close n on
  unfold edgeAge at drift
  unfold atPitch at low upper
  have dist := (sizes j.s room).2.2
  have charge : j.s.compute + j.s.compute + 4*j.s.Q ≤ j.s.U := by
    apply add_le_add _ le_rfl
    exact le_self_add.trans le_self_add
  omega

end LiveWindow
end WindowCost

end Stage

end
end Gacs.Paper.Frontier

