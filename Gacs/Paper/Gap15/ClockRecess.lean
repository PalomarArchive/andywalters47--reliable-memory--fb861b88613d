module

public import Gacs.Paper.Gap15.ClockBound
public import Gacs.Paper.S17.ShoulderLayer

/-! G · §16.4 → §20.2. In a protected row, both short pin chains clear on pitches at least Δ from the ends. The ports beyond the row may have arbitrary values. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Solid
variable {p : Design} {δ : ℝ} {j : Stage p δ} {o : ℤ} {w : Time} {i : ℕ}


theorem quietLine (h : j.Solid o a b) (inside : recessed j.s Twelve.reach k)
    (start : j.pinTime a Twelve.reach ≤ t) (fin : t ≤ b) (r : Bool) :
    ¬shortPin r Twelve.reach (stateRow j.r j.h o t k).frozen := by
  let atK := fun n : ℕ => if r then k+n else k-n
  have root : atK 0 = k := by simp [atK]
  have on (i : ℕ) (g : i < Twelve.reach) : 0 < atK i ∧ atK i+1 < j.s.Q := by
    unfold recessed at inside
    dsimp [atK]
    split <;> omega
  have first : a ≤ t := le_self_add.trans start
  have link (i : ℕ) (g : i < Twelve.reach) :
      Gap15.near j.A (Nineteen.place j.s o (atK i)) r =
        Nineteen.place j.s o (atK (i+1)) := by
    cases r
    · have eq : k-i = k-(i+1)+1 := by unfold recessed at inside; omega
      simp only [atK,Bool.false_eq_true,ite_false,eq]
      exact (j.pitch_next o _).2
    simpa only [atK,ite_true,←Nat.add_assoc] using (j.pitch_next o (k+i)).1
  have links (i : ℕ) (g : i < Twelve.reach) (u : Time) (d : u ∈ Set.Icc a t) :
      Gap15.neighborsAt j.A (Nineteen.place j.s o (atK i)) r u := by
    obtain ⟨lt,gt⟩ := on i g
    have row := h.row u ⟨d.1,d.2.trans fin⟩
    have q := Nat.lt_of_succ_lt gt
    rcases j.pitch_link q row r with e|p
    · have idx := row.1.2 (atK i) q
      change (index (j.A.F (j.h (Nineteen.place j.s o (atK i)) u)).toHead) = _ at idx
      rw [endCell,idx,endAddr] at e
      change (atK i:ℤ) = (if r then (j.s.Q:ℤ)-1 else 0) at e
      split at e <;> omega
    exact p.2.1
  have clear := j.rear_empty (fun i => Nineteen.place j.s o (atK i)) start
    (fun i g => (h.run (Nat.lt_of_succ_lt (on i g).2)).during le_rfl first fin) link links
  rw [root] at clear
  exact clear

theorem quiet (h : j.Solid o a b) (inside : recessed j.s Twelve.reach k)
    (start : j.pinTime a Twelve.reach ≤ t) (fin : t ≤ b) :
    (stateRow j.r j.h o t k).frozen.val = 0 :=
  Stage.thaw (h.quietLine inside start fin false) (h.quietLine inside start fin true)

end Stage.Solid

end
end Gacs.Paper.Frontier
