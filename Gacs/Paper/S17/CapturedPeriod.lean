module

public import Gacs.Paper.S17.HalfCut
public import Gacs.Paper.S17.HighCapture

/-! §16.4 → §20.2. On complete rows a guarded pair forces an intervening high clock. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage.Closed
open Fifteen
variable {p : Design} {d : ℝ} {j : Stage p d} (e : j.Closed) {side : Bool}

/-- Expiry is impossible if the full member row survives.
An actual second candidate instead forces an intervening
late observation. The repeated payload commands need no
invariance assumption, including on the vacancy branch. -/
theorem late_or_missing (room : 400000000 ≤ j.s.plan.R)
    (safe : handover j.r j.h)
    (rows : ∀ t ∈ Set.Icc e.u e.v, members j.r j.h e.y t) :
    ∃ w, e.u < w ∧ w < e.v ∧ members j.r j.h e.y w ∧ highRow j.r j.h e.y w := by
  have discrete₀ := Nineteen.grid p.qread j.w j.n
  have visible : Twenty.protectedReads j.r j.h :=
    fun _ _ => transparent j.r j.h discrete₀ j.ground.regular safe
  obtain ⟨z,uz,w,_,_,action⟩ := DateProof.switch_cases (M:=j.M) (c:=j.c)
    discrete₀ j.ground.regular rfl rfl rfl j.ground visible
    e.centered.1 e.centered.2
  rcases action with h|⟨end',_,b,hb,_,lost⟩
  · have latest : Nineteen.last j.r j.h e.y e.v e.v :=
      ⟨le_rfl,lt_add_of_pos_right _ (DateProof.positive _),h.1,
        fun _ l g => (l.not_ge g).elim⟩
    have f := captured_first discrete₀ visible e.centered.1 e.centered.2
    have q := captured_final discrete₀ visible e.centered.1 e.centered.2 latest
    have live (t : Time) (l : t ∈ Set.Ico e.u e.v) :
        j.U.L.present (decoded j.r j.h e.y t) := by
      erw [throughout (right_discrete (decoded_grid j.r j.h discrete₀)) e.next l.1 l.2]
      exact e.centered.2.2.1
    have init := (Twenty.first j.r j.h e.centered.2).1
    have p₀ : e.v ≤ e.u+2*j.s.next.high :=
      e.centered.2.2.2.2.trans (add_le_add_left init _)
    have link := covers_end discrete₀ f e.next.1.le p₀ live h.1
    obtain ⟨k,uk,kv,_,_,old,hi⟩ :=
      another_capture discrete₀ f q e.next.1 link.2.2.2
    exact ⟨k,uk,kv,old,hi⟩
  have lo : z ≤ b ∧ b+halfRead j.s ≤ e.v := by
    rw [end',two_halves,←add_assoc]
    rcases hb with h|h
    · rw [h]; exact ⟨le_rfl,le_self_add⟩
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨le_self_add,le_rfl⟩
  have at_t : middleRead j.s b (b+56000020*j.s.high) :=
    ⟨le_rfl,(inside_duration room b).le⟩
  exact False.elim ((lost _ at_t).1 (rows _ ⟨(uz.trans lo.1).trans le_self_add,
    le_self_add.trans (at_t.2.trans lo.2)⟩))

end Stage.Closed

end
end Gacs.Paper.Frontier
