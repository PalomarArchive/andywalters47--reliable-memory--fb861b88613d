module

public import Gacs.Paper.Gap15.ClockVoteAt

/-! G · §16.4 → §§19–20. A surviving bit above Process was written on a real threshold crossing or changed at a later supported §13.2 transfer. The donor is traced separately across the row. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

def selected (j : Stage p e) (x : ℤ) (a b : Time) (d : Bool) :=
  ∃ u v, a < u ∧ v ≤ b ∧ Choice j x u v d

/-- Retrieve the last effective write of a register, allowing repeated
calls at the threshold, freezes, backward unit changes and clipped reads. -/
theorem source (r : MemberRun j.A x a b)
    (safe : ∀ t ∈ Set.Icc a b, ageAt j x t < j.s.U-1)
    (δ : ℕ) (read : j.L.S → Bool) (input : Time → Bool)
    (calls : ∀ (g : PairGrid j.A.h x x a b) {i}, i < g.n →
      j.h x (g.date (i+1)) ≠ j.h x (g.date i) →
      ∃ t, PhysicalRead j.A x t (g.date (i+1)) ∧ j.h x t = j.h x (g.date i) ∧
      read (j.h x (g.date (i+1))) =
        if ageAt j x t + δ = j.s.process then input t else read (j.h x t))
    (low : ageAt j x a + δ < j.s.process) (high : j.s.process < ageAt j x b + δ) :
    ∃ u v, a < u ∧ v ≤ b ∧ PhysicalRead j.A x u v ∧ ageAt j x u + δ = j.s.process ∧ ageAt j x v + δ = j.s.process+1 ∧
      input u = read (j.h x b) ∧ read (j.h x v) = read (j.h x b) := by
  apply sourceAt r safe j.s.process δ read input _ low high
  intro g i on changed
  obtain ⟨l,p,h,s⟩ := calls g on changed
  exact ⟨l,p,h,fun _ => s⟩

def origin (j : Stage p e) (x : ℤ) (a b : Time) (d : Bool) :=
  selected j x a b d ∨ copied j x a b d

theorem origin.extend (h : origin j x a t d) (later : t ≤ b) :
    origin j x a b d := by
  rcases h with ⟨u,v,lo,hi,c⟩|⟨u,v,lo,hi,c⟩
  · exact Or.inl ⟨u,v,lo,hi.trans later,c⟩
  exact Or.inr ⟨u,v,lo,hi.trans later,c⟩

/-- A mark dropped in a call before the last two ages came from an unmarked neighbor. -/
theorem dropped {w : Time} (clear : Control.cleared (j.inputAt x w)) (soon : ageAt j x w+2 < j.s.U) :
    ∃ side, Control.grantsBit (j.inputAt x w) Control.doomTrack side ∧
      ((Control.cells (j.inputAt x w)).side side).doomed = false :=
  Control.cleared.donor _ clear soon

theorem traverse (r : MemberRun j.A x a b)
    (safe : ∀ t ∈ Set.Icc a b, ageAt j x t < j.s.U-1)
    (early : ∀ t ∈ Set.Ico a b, ageAt j x t+2 < j.s.U)
    (low : ageAt j x a < j.s.process) (high : j.s.process < ageAt j x b) :
    origin j x a b (bit j x b) := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x r.first
  have advance (i : ℕ) (on : i ≤ g.n) (late : j.s.process < ageAt j x (g.date i)) :
      origin j x a (g.date i) (bit j x (g.date i)) := by
    induction i with
    | zero =>
      rw [g.first] at late
      exact False.elim (late.asymm low)
    | succ i ih =>
      have prev := Nat.le_of_succ_le on
      have tick := g.strict i (i+1) (Nat.lt_succ_self _) on
      have carry (past : j.s.process < ageAt j x (g.date i))
          (eq : bit j x (g.date (i+1)) = bit j x (g.date i)) :
          origin j x a (g.date (i+1)) (bit j x (g.date (i+1))) := by
        rw [eq]
        exact (ih prev past).extend tick.le
      by_cases same : j.h x (g.date (i+1)) = j.h x (g.date i)
      · apply carry
        · unfold ageAt at late ⊢;rwa [same] at late
        · unfold bit;rw [same]
      obtain ⟨w,call,hold,write⟩ := commit r safe g on same
      have cur : ageAt j x w = ageAt j x (g.date i) := by unfold ageAt;rw [hold]
      have up := (ordinary_upper (j.pin_step r g on)).resolve_right (fun rev =>
        (safe _ ⟨(g.point on).1,(g.point on).2.1⟩).ne rev.2)
      change ageAt j x (g.date (i+1)) ≤ ageAt j x (g.date i)+1 at up
      have start : a < w := by
        by_contra! old
        have fix : j.h x a = j.h x w := call.held a old ((g.point prev).1.trans_lt tick)
        have back : ageAt j x a = ageAt j x w := by unfold ageAt;rw [fix]
        omega
      by_cases decision : ageAt j x w = j.s.process
      · rw [ite_eq_left decision] at write
        exact Or.inl ⟨w,_,start,le_rfl,call,decision,by omega,write.symm,rfl⟩
      rw [ite_eq_right decision] at write
      by_cases old : bit j x w = bit j x (g.date (i+1))
      · apply carry (by omega)
        unfold bit at old ⊢
        rwa [hold,eq_comm] at old
      have moving : (Control.cells (j.inputAt x w)).center.age.val ≠ 0 := by
        change ageAt j x w ≠ 0
        omega
      have before : (Control.cells (j.inputAt x w)).center.age.val ≠ j.s.U-1 := by
        change ageAt j x w ≠ j.s.U-1
        rw [cur]
        exact (safe _ ⟨(g.point prev).1,(g.point prev).2.1⟩).ne
      by_cases clear : Control.cleared (j.inputAt x w)
      · rw [Control.headDoom_cleared _ clear] at write
        have calm := Control.steady_late clear.late
        obtain ⟨side,grant,out⟩ := dropped clear
          (cur ▸ early _ ⟨(g.point prev).1,tick.trans_le (g.point on).2.1⟩)
        exact Or.inr ⟨w,_,start,le_rfl,call,by omega,late,calm,old,rfl,side,grant,out.trans write.symm⟩
      rw [Control.headDoom_nonzero _ moving before clear] at write
      have changed : Control.keepDoom (j.inputAt x w) ≠ (Control.cells (j.inputAt x w)).center.doomed :=
        fun h => old (write.trans h).symm
      obtain ⟨phase,side,grant,out⟩ := donor changed
      exact Or.inr ⟨w,_,start,le_rfl,call,by omega,late,phase.1,old,rfl,side,grant,out.trans write.symm⟩
  have end' := advance g.n le_rfl (g.last.symm ▸ high)
  rwa [g.last] at end'

end Ballot
end Stage

end
end Gacs.Paper.Frontier
