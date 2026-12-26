module

public import Race.HueJoin25
public import Cont32.Coin

/-! The bottom of the hierarchy as data. The rest of the proof reads the physical
medium only through the facts collected here. A discrete automaton is one instance:
its dwell lasts exactly one row. A clock cell in continuous time is another: there a
dwell lasts between `lo` and `up` time slices.

A row is one time slice. Raw letters are the states of the physical medium; `out` is
the letter of the simulated automaton that a raw letter represents. -/

@[expose] public section

namespace Cont32
open MeasureTheory Gacs.Paper
open Gacs.Strong (Word)
open Seven (Paths MarkedRule timeMark region covers)
open scoped Classical ENNReal
noncomputable section

/-- The simulated history repeats the line shifted by k. -/
def carry {q : ℕ} (k : ℤ) (w : Paths q) : Paths q := fun n x => w n (x+k)

/-- The physical dwell period in slices. -/
def dwell (lo up : ℕ) (p : 0 < lo) (o : lo ≤ up) : Ten.Period :=
  ⟨lo,up,by exact_mod_cast p,by exact_mod_cast o⟩

structure Ground where
  lo : ℕ
  up : ℕ
  pos : 0 < lo
  ordered : lo ≤ up
  close : 2000000*up ≤ 2000001*lo
  raw : ℕ → ℕ
  /-- The raw letter in which a cell starts. -/
  init : ∀ {q}, Word (q+1) → Word (raw q)
  out : ∀ {q}, Word (raw q) → Word (q+1)
  back : ∀ {q} (a : Word (q+1)), out (init a) = a
  mark : ∀ {q}, MarkedRule q → Paths (raw q) → History ℤ (Ten.Base q)
  grid : ∀ {q} (Tr : MarkedRule q) (w : Paths (raw q)), discrete (mark Tr w)
  regular : ∀ {q} (Tr : MarkedRule q) (w : Paths (raw q)), Regular (Ten.base q).vacancy 1 (mark Tr w)
  /-- The flag never hides the represented letter. -/
  shows : ∀ {q} (Tr : MarkedRule q) (w : Paths (raw q)) (x : ℤ) (t : Time), (mark Tr w x t).1 = out (w ⌊t⌋₊ x)
  /-- No cell is flagged during the first period. -/
  early : ∀ {q} (Tr : MarkedRule q) (w : Paths (raw q)) (x : ℤ) (t : Time), t < up → (mark Tr w x t).2 = false
  /-- The state at a site is read off the past of three sites. -/
  look : ∀ {q} (Tr : MarkedRule q) (w v : Paths (raw q)) (x : ℤ) (t : Time),
    (∀ n ≤ ⌊t⌋₊, ∀ y, x-1 ≤ y → y ≤ x+1 → w n y = v n y) → mark Tr w x t = mark Tr v x t
  /-- The noise has this rule in it, up to an error of size ε per window. -/
  near : ∀ {q}, MarkedRule q → Seven.Wide.Noise (raw q) → ℝ → Prop
  near_mono : ∀ {q} {Tr : MarkedRule q} {P : Seven.Wide.Noise (raw q)} {a b : ℝ}, near Tr P a → a ≤ b → near Tr P b
  exact : ∀ {q} {Tr : MarkedRule q} {P : Seven.Wide.Noise (raw q)} {a : ℝ}, near Tr P a → P.rate = 0
  restores : ∀ {q} {Tr : MarkedRule q} {P : Seven.Wide.Noise (raw q)} {ε : ℝ}, near Tr P ε → 0 ≤ ε →
    Ten.restores P ⟨1,up,Nat.one_pos,by exact_mod_cast pos.trans_le ordered⟩
      (fun w => Ten.damage (Ten.base q).bad (mark Tr w)) (ENNReal.ofReal (4*ε))
  /-- From a clean start nothing but a flag breaks a rule of the medium. -/
  prohibited : ∀ {q} {Tr : MarkedRule q}, timeMark Tr → ∀ {w : Paths (raw q)} {a : Word (q+1)}, (w 0 = fun _ => init a) →
    ∀ {i : Ten.Computation}, (∀ j, i ≠ .rand j) → ∀ x t,
      ¬Ten.violation (Ten.base q) (Ten.baseTr Tr) 1 (dwell lo up pos ordered) (mark Tr w) x t i
  /-- A coin is decided by letters written at its own site after the anchor. -/
  coin : ∀ {q} {Tr : MarkedRule q} {P : Seven.Wide.Noise (raw q)} {ε : ℝ}, near Tr P ε → 0 ≤ ε → timeMark Tr →
    ∀ (a : Word (q+1)) (j : Bool) (x : ℤ) (t : Time),
      tossed P {z | z.1 = x ∧ t < z.2 ∧ z.2 ≤ t+3*up} (ENNReal.ofReal (1/2+ε)) (ENNReal.ofReal (1/2+ε))
        {w | (w 0 = fun _ => init a) ∧
          Ten.violation (Ten.base q) (Ten.baseTr Tr) 1 (dwell lo up pos ordered) (mark Tr w) x t (.rand j)}
  /-- In an undamaged neighbourhood a cell copies its neighbours within a sixteenth of the
  shortest dwell after each of its switches. -/
  quick : ∀ {q} {Tr : MarkedRule q}, timeMark Tr → ∀ {w : Paths (raw q)} {a : Word (q+1)}, (w 0 = fun _ => init a) →
    ∀ x u t, Gacs.Paper.switch (mark Tr w) x u → Seven.nextSwitch (mark Tr w) x u t → (mark Tr w x u).2 = false →
      (∀ b, b ≤ t → t ≤ b+2*(up:Time) → Ten.clear (Ten.base q) 1 up (mark Tr w) x b true) →
      ∃ v, u < v ∧ v ≤ u+(lo:Time)/16 ∧
        Ten.produced (Ten.base q) (Ten.baseTr Tr) (Ten.neighborhood (Ten.base q) 1 (atTime (mark Tr w) v) x) (mark Tr w x t)

end
end Cont32

namespace Moved.Gacs.Paper.Eleven
open MeasureTheory Cont32
open scoped Classical ENNReal
noncomputable section
variable (G : Ground)


/-! ### Scales -/

def lower (R : ℕ) [_root_.Gacs.Paper.Eleven.Band R] : ℕ → ℕ
  | 0 => G.lo
  | n+1 => lower R n * _root_.Gacs.Paper.Eleven.loFactor R n

def upper (R : ℕ) [_root_.Gacs.Paper.Eleven.Band R] : ℕ → ℕ
  | 0 => G.up
  | n+1 => upper R n * _root_.Gacs.Paper.Eleven.hiFactor R n


theorem scales_pos {R : ℕ} [_root_.Gacs.Paper.Eleven.Band R] (r : 23 ≤ R) (n : ℕ) :
    0 < _root_.Gacs.Paper.Eleven.B R n ∧ 0 < lower G R n ∧ 0 < upper G R n := by
  refine ⟨(_root_.Gacs.Paper.Eleven.scales_pos r n).1,?_⟩
  induction n with
  | zero => exact ⟨G.pos,G.pos.trans_le G.ordered⟩
  | succ n ih =>
    obtain ⟨l,u,g,_⟩ := _root_.Gacs.Paper.Eleven.large_factors r n
    exact ⟨Nat.mul_pos ih.1 (show 0 < _root_.Gacs.Paper.Eleven.loFactor R n by omega),
      Nat.mul_pos ih.2 (show 0 < _root_.Gacs.Paper.Eleven.hiFactor R n by omega)⟩

theorem ordered {R : ℕ} [_root_.Gacs.Paper.Eleven.Band R] (r : 23 ≤ R) (n : ℕ) : lower G R n ≤ upper G R n := by
  induction n with
  | zero => exact G.ordered
  | succ n ih =>
    obtain ⟨_,a,b,_⟩ := _root_.Gacs.Paper.Eleven.large_factors r n
    exact Nat.mul_le_mul ih (a.trans b)

private theorem floor_cost (f : _root_.Gacs.Paper.Eleven.Layout) (n : ℕ) :
    32075*9^n*(f.R*_root_.Gacs.Paper.Eleven.Q f.R n) ≤ _root_.Gacs.Paper.Eleven.loFactor f.R n := by
  have a := f.wide
  have b : 3 ≤ 2*f.K+1 := by have := f.positive; omega
  have h : 81*9^n ≤ _root_.Gacs.Paper.Eleven.P f.R (n+1) := by
    rw [(_root_.Gacs.Paper.Eleven.pack_eq f _).1]
    convert (Nat.pow_le_pow_left a (n+1+1)) using 1
    ring
  have g : 32076*9^n*(f.R*_root_.Gacs.Paper.Eleven.Q f.R n) ≤ _root_.Gacs.Paper.Eleven.U f.R n := by
    rw [_root_.Gacs.Paper.Eleven.charge]
    calc
      _ = 132 * ((3*f.R*(81*9^n))*_root_.Gacs.Paper.Eleven.Q f.R n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul
         (Nat.mul_le_mul_right _ b) h).trans (Nat.le_add_right _ 13)))
  have c := (_root_.Gacs.Paper.Eleven.period_factors f.large n).1
  rw [← c] at g
  have r := Nat.mul_le_mul_right (f.R*_root_.Gacs.Paper.Eleven.Q f.R n) (show 1 ≤ 9^n by exact Nat.one_le_pow _ _ (by decide))
  linarith only [r,g]

/-- Even with a physical dwell ratio of 1.0000005 the ratio stays below 1.000071. -/
theorem Layout.tight (f : _root_.Gacs.Paper.Eleven.Layout) (n : ℕ) :
    1000000*upper G f.R n ≤ 1000071*lower G f.R n := by
  have p : 2000000*9^n*upper G f.R n ≤ (2000142*9^n-141)*lower G f.R n := by
    induction n with
    | zero => simpa [upper,lower] using G.close
    | succ n ih =>
      have g := floor_cost f n
      have h : _root_.Gacs.Paper.Eleven.hiFactor f.R n = _root_.Gacs.Paper.Eleven.loFactor f.R n + 2*(f.R*_root_.Gacs.Paper.Eleven.Q f.R n) := by
        obtain ⟨a,b⟩ := _root_.Gacs.Paper.Eleven.period_factors f.large n
        omega
      have r : 0 < 9^n := pow_pos (by decide) _
      have cap : 9*(2000142*9^n-141)*_root_.Gacs.Paper.Eleven.hiFactor f.R n ≤ (2000142*9^(n+1)-141)*_root_.Gacs.Paper.Eleven.loFactor f.R n := by
        have v : 2000142*9^(n+1)-141 = 9*(2000142*9^n-141)+1128 := by rw [pow_succ]; omega
        rw [v,h,mul_add,add_mul _ 1128]
        apply Nat.add_le_add_left
        calc
          _ = (18*(2000142*9^n-141))*(f.R*_root_.Gacs.Paper.Eleven.Q f.R n) := by ring
          _ ≤ (1128*(32075*9^n))*(f.R*_root_.Gacs.Paper.Eleven.Q f.R n) := Nat.mul_le_mul_right _ (by omega)
          _ = 1128*(32075*9^n*(f.R*_root_.Gacs.Paper.Eleven.Q f.R n)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ g
      rw [upper,lower]
      calc
        _ = (9*_root_.Gacs.Paper.Eleven.hiFactor f.R n)*(2000000*9^n*upper G f.R n) := by ring
        _ ≤ (9*_root_.Gacs.Paper.Eleven.hiFactor f.R n)*((2000142*9^n-141)*lower G f.R n) := Nat.mul_le_mul_left _ ih
        _ = 9*(2000142*9^n-141)*_root_.Gacs.Paper.Eleven.hiFactor f.R n*lower G f.R n := by ring
        _ ≤ _ := by
          convert Nat.mul_le_mul_right (lower G f.R n) cap using 1
          ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*9^n by positivity)
  convert p.trans (Nat.mul_le_mul_right (lower G f.R n) (Nat.sub_le (2000142*9^n) 141))
    using 1 <;> ring

/-- Upper periods in units of the physical one. -/
theorem upper_period (f : _root_.Gacs.Paper.Eleven.Layout) (n : ℕ) (paid : _root_.Gacs.Paper.Eleven.funded f) :
    upper G f.R n ≤ G.up * f.R^(n*(n+5)) := by
  induction n with
  | zero => simp [upper]
  | succ n ih =>
    rw [upper]
    exact (Nat.mul_le_mul ih (_root_.Gacs.Paper.Eleven.upper_factor f n paid)).trans_eq (by rw [mul_assoc,← pow_add]; ring)

/-- The upper/lower ratio still leaves the retry lock its room. -/
theorem Layout.lock_cost (f : _root_.Gacs.Paper.Eleven.Layout) (n : ℕ) : 402 * upper G f.R n ≤ 403 * lower G f.R n := by
  have := Layout.tight G f n
  omega

theorem Layout.windows_cost (f : _root_.Gacs.Paper.Eleven.Layout) (n : ℕ) :
    2095700*upper G f.R n + lower G f.R n ≤ 2095850*lower G f.R n := by
  have := Layout.tight G f n
  omega


end
end Moved.Gacs.Paper.Eleven
