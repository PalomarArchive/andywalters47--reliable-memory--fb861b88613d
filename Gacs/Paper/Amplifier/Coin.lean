module

public import Gacs.Paper.Amplifier.Orbit

/-! Consumer E, §20.3. Keep the lower
coin event guarded by the entire W₀, but
spend only in its part strictly after the
anchor. This is what a stopped use needs. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Seven (Rectangle region covers)
variable {b : Bottom} {c : ℝ} (u : Orbit b) (m : Trial b c)

def future (f : Layout) (n : ℕ) (x : ℤ) (a : Time) : Rectangle :=
  ⟨Ten.lo (B f.R n) x false,Ten.hi (B f.R n) x false,a,a+3*upper f.R n⟩

def compEvent (n : ℕ) (i : Ten.Computation) (x : ℤ) (a : Time) : Set (Sample b) :=
  let M := rob u m n
  match i with
  | .rand j => {w | w ∈ starts m ∧ Ten.clear M.L M.B M.P.upper (hist u n w) x a false ∧
      ∃ r s, Ten.dates12 M.L M.P (hist u n w) x a r s ∧
        M.L.present (hist u n w x s) ∧ M.L.rand (hist u n w x s) = j}
  | i => starts m ∩ M.event (hist u n) (.comp i x a)

/-- The reserve prices only coins read at an
occupied output. The physical test forgets
this guard, hence bounds that event. -/
theorem physical_coin (j : Bool) (x : ℤ) (a : Time) {w : Sample b}
    (h : w ∈ compEvent u m 0 (.rand j) x a) : Ten.broken b.tr w x a (.rand j) := by
  obtain ⟨_,clean,r,s,k,_,v⟩ := h
  have unit : (rob u m 0).P = Ten.one := by
    change Eleven.period b.plan.large 0 = Ten.one
    simp only [Eleven.period,Ten.one,Eleven.lower,Eleven.upper,Nat.cast_one]
  rw [unit] at clean k
  exact ⟨clean,r,s,k,v⟩

/-- Every charged test satisfies the original
condition. This forgets occupancy only in
the Rand branch. -/
theorem in_original (n : ℕ) (i : Ten.Computation) (x : ℤ) (a : Time) :
    compEvent u m n i x a ⊆ starts m ∩ (rob u m n).event (hist u n) (.comp i x a) := by
  cases i with
  | rand =>
    rintro w ⟨k,g,r,s,h,_,e⟩
    exact ⟨k,g,r,s,h,e⟩
  | _ => exact Set.Subset.rfl

def price (n : ℕ) := ENNReal.ofReal (1/2+bias b.plan.R m.η n)

def randomPaid (n : ℕ) := ∀ j x a,
  covers m.matrix (region (future b.plan n x a)) (compEvent u m n (.rand j) x a) (price m n)

/-- Every expense on this smaller rectangle
is authorized in the full test support. -/
theorem included (n : ℕ) (j : Bool) (x : ℤ) (a : Time) :
    region (future b.plan n x a) ⊆ region ((rob u m n).support (.comp (.rand j) x a)) := by
  rintro z ⟨space,low,high⟩
  exact ⟨space,lt_of_le_of_lt tsub_le_self low,high⟩

/-- In the actual first layer the
future support suffices by charging just
the one physical coin attempt, even with
replacement by an arbitrary nearby table. -/
theorem first_random : randomPaid u m 0 := by
  intro j x a
  have p : price m 0 = ENNReal.ofReal (1/2+m.η) := by simp [price,bias]
  rw [p]
  apply Seven.monotone (Seven.wrongOr_paid m.near (Ten.coin_inside x a) j) _ _ le_rfl
  · intro z h
    have t := Ten.coin_subset x a h
    refine ⟨t.1,h.2.1,?_⟩
    change z.2 ≤ a+3*(upper b.plan.R 0:Time)
    exact le_trans h.2.2 (add_le_add_right (by norm_num [upper]) a)
  · intro w h
    exact Or.inr ((Ten.coin_iff b.marked j).mp (physical_coin u m j x a h)).2

end
end Gacs.Paper.SelfOrg
