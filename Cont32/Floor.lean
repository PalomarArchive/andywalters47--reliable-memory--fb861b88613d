module

public import Cont32.Ground

/-! The bottom level over any ground: damage, its iterates, their prices, and the
computation rules of Condition 10.16. Every name is the old name under `Moved`, so that
the levels above can be carried over without change. -/

@[expose] public section

namespace Moved.Gacs.Paper.Ten
open MeasureTheory Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Ten
open _root_.Gacs.Paper.Seven (Paths MarkedRule Det Rand timeMark)
open _root_.Gacs.Strong (Word)
open scoped Classical ENNReal
noncomputable section
variable (G : Ground) {q : ℕ}

def one : Period := dwell G.lo G.up G.pos G.ordered
def bottomSize : Size := ⟨1,G.up,Nat.one_pos,by exact_mod_cast G.pos.trans_le G.ordered⟩

structure Scales where
  size : ℕ → Size
  first : size 0 = bottomSize G
  step : ∀ n, Step (size n) (size (n+1))

variable (L : Scales G)


variable (Tr : MarkedRule q)

def mark (w : Paths (G.raw q)) : History ℤ (Base q) := G.mark Tr w
def marks (w : Paths (G.raw q)) := damage (base q).bad (mark G Tr w)

theorem regular (w : Paths (G.raw q)) : Regular (base q).vacancy 1 (mark G Tr w) := G.regular Tr w

theorem base_initial (w : Paths (G.raw q)) (x : ℤ) : (base q).present (mark G Tr w x 0) := by
  change (G.mark Tr w x 0).2 ≠ true
  rw [G.early Tr w x 0 (by exact_mod_cast G.pos.trans_le G.ordered)]
  exact Bool.false_ne_true

theorem base_late (w : Paths (G.raw q)) (x : ℤ) (t : Time) (h : t < G.up) : point x t ∉ marks G Tr w := by
  intro a
  have b : (G.mark Tr w x t).2 = true := (damage_iff ..).mp a
  rw [G.early Tr w x t h] at b
  exact Bool.false_ne_true b

theorem base_positive (w : Paths (G.raw q)) : positive (marks G Tr w) := by
  rintro _ ⟨x,t,rfl,f⟩
  have pos : 0 < t := lt_of_le_of_ne zero_le (by
    rintro rfl
    exact base_initial G Tr w x f)
  exact neg_neg_of_pos (NNReal.coe_pos.mpr pos)

theorem base_view : View (marks G Tr) 1 0 := by
  intro w w' x h eq
  by_cases pos : 0 ≤ h
  · let t : Time := ⟨h,pos⟩
    have bound : (↑⌊t⌋₊ : ℝ) ≤ h :=
      by exact_mod_cast NNReal.coe_le_coe.mpr (Nat.floor_le (zero_le : 0 ≤ t))
    change point x t ∈ damage _ _ ↔ point x t ∈ damage _ _
    rw [damage_iff,damage_iff,mark,mark,G.look Tr w w' x t fun n l y a b => eq n (by
      have : (n:ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast l
      linarith) y a b]
  · constructor
    · intro u
      have a := base_positive G Tr w _ u
      dsimp only at a
      linarith
    · intro u
      have a := base_positive G Tr w' _ u
      dsimp only at a
      linarith

def islands : ℕ → Paths (G.raw q) → Marks
  | 0 => marks G Tr
  | n+1 => fun w => lift (L.size n) (L.size (n+1)) (islands n w)

def radius : ℕ → ℤ
  | 0 => 1
  | n+1 => radius n + 5*(L.size (n+1)).B + 15*(L.size n).B

def future : ℕ → ℝ
  | 0 => 0
  | n+1 => future n + 5*(L.size (n+1)).T + 15*(L.size n).T

def startup : ℕ → Paths (G.raw q) → Marks
  | 0 => marks G Tr
  | n+1 => fun w => boot (L.size n) (L.size (n+1)) (startup n w)

variable (n : ℕ)

theorem startup_positive (w : Paths (G.raw q)) : positive (startup G L Tr n w) := by
  induction n with
  | zero => exact base_positive G Tr w
  | succ n ih => exact fun p h => ih p (boot_sub _ _ _ h)

theorem startup_view : View (startup G L Tr n) (radius G L n) (future G L n) := by
  induction n with
  | zero => exact base_view G Tr
  | succ n ih => exact ih.boot_up _ _ (L.step n)

theorem startup_obs : Observations (L.size n) (startup G L Tr n) :=
  (startup_view G L Tr n).observations (startup_positive G L Tr n) _

theorem startup_late (w : Paths (G.raw q)) (p : Point)
    (late : 1+10*(L.size n).T ≤ -p.2) :
    p ∈ startup G L Tr n w ↔ p ∈ islands G L Tr n w := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [startup,islands]
    have old : p ∈ boot (L.size n) (L.size (n+1)) (startup G L Tr n w) ↔
        p ∈ lift (L.size n) (L.size (n+1)) (startup G L Tr n w) := by
      refine ⟨fun h => ?_,lift_boot⟩
      by_contra miss
      linarith [(extra_date h miss).2,(L.step n).bigH,(L.size n).period]
    rw [old]
    apply local_lift
    intro z h
    apply ih
    linarith [h.2.2,(L.step n).bigH,(L.size n).period]

/-! ### Computation rules -/

def broken (w : Paths (G.raw q)) (x : ℤ) (a : Time) (i : Computation) :=
  violation (base q) (baseTr Tr) 1 (one G) (mark G Tr w) x a i

variable {Tr} {w : Paths (G.raw q)} {x : ℤ} {a : Time} {j : Bool}

theorem occupied_time (f : clear (base q) 1 G.up (mark G Tr w) x a j) {u : Time}
    (t : active G.up a u) : (base q).present (mark G Tr w x u) :=
  f.good (center_in (by decide) x j) t

theorem no_date0 (f : clear (base q) 1 G.up (mark G Tr w) x a j) (v : Time) :
    ¬date0 (base q) (one G) (mark G Tr w) x a v :=
  fun d => d.1 (occupied_time G f ⟨by
      have p : (0:Time) < G.up := by exact_mod_cast G.pos.trans_le G.ordered
      have : a < a + (3*G.up : Time) := lt_add_of_pos_right _ (by positivity)
      calc a < a + (3*G.up : Time) := this
        _ = (a+(one G).upper) + 2*G.up := by change _ = (a+(G.up:Time)) + 2*G.up; ring,
    add_le_add_right (by
      change (G.up:Time) ≤ 3*G.up
      exact le_mul_of_one_le_left' (by norm_num)) a⟩)

theorem prohibited (m : timeMark Tr) {b : Word (q+1)} (s : w 0 = fun _ => G.init b)
    {i : Computation} (other : ∀ j, i ≠ .rand j) : ¬broken G Tr w x a i :=
  G.prohibited m s other x a

end
end Moved.Gacs.Paper.Ten

namespace Moved.Gacs.Paper.Eleven
open MeasureTheory Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Eleven
open _root_.Gacs.Paper.Ten (Rob Base Alphabet countBound)
open _root_.Gacs.Paper.Seven (Paths MarkedRule timeMark)
open _root_.Gacs.Strong (Word)
open scoped Classical ENNReal
noncomputable section
variable (G : Ground) {R : ℕ} [τ : Band R] (r : 23 ≤ R) (n : ℕ)

def period (r : 23 ≤ R) (n : ℕ) : Ten.Period where
  lower := lower G R n
  upper := upper G R n
  pos := by exact_mod_cast (scales_pos G r n).2.1
  ordered := by exact_mod_cast ordered G r n

def size (r : 23 ≤ R) (n : ℕ) : Ten.Size where
  B := B R n
  T := upper G R n
  space := (scales_pos G r n).1
  period := by exact_mod_cast (scales_pos G r n).2.2

def step (r : 23 ≤ R) (n : ℕ) : Ten.Step (size G r n) (size G r (n+1)) where
  Q := Q R n
  width := rfl
  wideW := by
    change 240*B R n ≤ B R n * Q R n
    rw [mul_comm]
    apply Nat.mul_le_mul_left
    exact le_trans (show 240 ≤ 23^2 by norm_num)
      ((Nat.pow_le_pow_left r 2).trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 23) r) (Nat.le_add_left 2 n)))
  bigH := by
    obtain ⟨l,g,e,_⟩ := large_factors r n
    have bound := Nat.mul_le_mul_left (upper G R n) (l.trans (g.trans e))
    rw [mul_comm] at bound
    change 23*(upper G R n:ℝ) ≤ (upper G R (n+1):ℝ)
    exact_mod_cast (show 23*upper G R n ≤ upper G R (n+1) from bound)

def scales (r : 23 ≤ R) : Ten.Scales G where
  size := size G r
  first := by simp [size,B,upper,Ten.bottomSize]
  step := step G r

theorem true_ratio : (size G r (n+1)).T / (size G r n).T = hiFactor R n := by
  apply (div_eq_iff (size G r n).period.ne').mpr
  simp only [size,upper,Nat.cast_mul]
  rw [mul_comm]

theorem startup_count {u : ℝ} (up : 0 < u) :
    1 ≤ countBound (step G r n) ∧
    countBound (step G r n)^2 * error R u n ^ 2 ≤ error R u (n+1) := by
  have eq : countBound (step G r n) = 169*(Q R n:ℝ)*hiFactor R n := by
    rw [countBound,_root_.Gacs.Paper.Ten.U,true_ratio,Nat.ceil_natCast]
    rfl
  rw [eq]
  have h : (hiFactor R n:ℝ) ≤ 2*U R n := by exact_mod_cast (large_factors r n).2.2.2
  have q1 : (1:ℝ) ≤ Q R n := by
    exact_mod_cast (show 1 ≤ Q R n from (by decide : 1 ≤ 23).trans (r.trans (base_factors r n).1))
  have h1 : (1:ℝ) ≤ hiFactor R n := by
    obtain ⟨a,b,c,_⟩ := large_factors r n
    exact_mod_cast (show 1 ≤ hiFactor R n by omega)
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith) h1
  · have a := (positive r up n).1
    rw [error,← mul_pow,cDam,area,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (Q R n:ℝ)*error R u n),
      show 0 ≤ (Q R n:ℝ)*U R n*error R u n by positivity]

/-- The prices of the levels are those of the discrete medium. -/
def StartupPrices : Prop :=
  ∀ {R : ℕ} [Band R] (r : 23 ≤ R) {k : ℕ} (Tr : MarkedRule k)
    {P : _root_.Gacs.Paper.Seven.Wide.Noise (G.raw k)} {u q : ℝ},
    0 < u → u ≤ threshold R → 0 < q → q ≤ 1 → G.near Tr P (q*u^2) →
    ∀ n, _root_.Gacs.Paper.Ten.restores P (size G r n) (Ten.islands G (scales G r) Tr n)
        (ENNReal.ofReal (q * error R u n ^ 2 / 4)) ∧
      _root_.Gacs.Paper.Ten.restores P (size G r n) (Ten.startup G (scales G r) Tr n)
        (ENNReal.ofReal (q * error R u n / 2))

theorem startupPrices : StartupPrices G := by
  intro R _ r k Tr P u q up us qp qu near n
  induction n with
  | zero =>
    have base := G.restores near (by positivity)
    have first : size G r 0 = Ten.bottomSize G := (scales G r).first
    rw [first,error]
    constructor
    · rw [show q*(4*u)^2/4 = 4*(q*u^2) by ring]
      exact base
    · intro c
      apply _root_.Gacs.Paper.Seven.monotone (base c) (Set.Subset.refl _) (Set.Subset.refl _)
      apply ENNReal.ofReal_le_ofReal
      linarith only [show 0 ≤ q*u by positivity,
        mul_le_mul_of_nonneg_left (startup_small r us) (by positivity : 0 ≤ q*u)]
  | succ n ih =>
    have ap := (positive r up n).1
    have bp := (positive r up (n+1)).1
    obtain ⟨large,fund⟩ := startup_count G r n up
    obtain ⟨ordinary,single,pair⟩ := startup_arithmetic large fund qp qu
    constructor
    · exact _root_.Gacs.Paper.Ten.restore_step (step G r n) ih.1
        ((_root_.Gacs.Paper.Ten.cost_eq _ (by positivity)).le.trans (ENNReal.ofReal_le_ofReal ordinary))
    · rw [show q*error R u (n+1)/2 =
        q*error R u (n+1)/4 + q*error R u (n+1)/4 by ring]
      refine _root_.Gacs.Paper.Ten.startup_step (step G r n) ih.1 ih.2 ?_ (by positivity) (by positivity) single pair
      intro w p h
      by_cases ordinary : p ∈ _root_.Gacs.Paper.Ten.lift (size G r n) (size G r (n+1)) (Ten.startup G (scales G r) Tr n w)
      · exact Or.inl ordinary
      refine Or.inr ((Ten.startup_late G (scales G r) Tr n w p ?_).mp h.1)
      change 1+10*(size G r n).T ≤ -p.2
      linarith [(_root_.Gacs.Paper.Ten.extra_date h ordinary).1,(size G r n).period]

/-! ### The first robust medium -/

variable {q : ℕ} (sleep : Set (Word (q+1))) (fit : Word (q+1) → Word (q+1) → Prop) {Tr : MarkedRule q} (m : timeMark Tr)
  (f : Layout) {η : ℝ} (e : 0 < η) (s : η ≤ threshold f.R)

def firstRobust : Rob (Base q) (Word q × Bool) :=
  { _root_.Gacs.Paper.Eleven.firstRobust sleep fit m f e s with P := period G f.large 0 }

/-- As in the discrete medium: the fit relation and the latent letters do not change
which rules are broken at the bottom. -/
theorem firstEvent (i : _root_.Gacs.Paper.Ten.Computation) (x : ℤ) (a : Time) :
    (firstRobust G sleep fit m f e s).event (Ten.mark G Tr) (.comp i x a) =
      {w | Ten.broken G Tr w x a i} := by
  ext w
  cases i with
  | newborn =>
    constructor
    · rintro ⟨guard,v,stamp,_⟩
      exact (Ten.no_date0 G (Tr := Tr) (w := w) (x := x) (a := a) (j := true) guard v stamp).elim
    · rintro ⟨guard,v,stamp,_⟩
      exact (Ten.no_date0 G (Tr := Tr) (w := w) (x := x) (a := a) (j := true) guard v stamp).elim
  | noBirth =>
    have p : (0:Time) < G.up := by exact_mod_cast G.pos.trans_le G.ordered
    have now : _root_.Gacs.Paper.Ten.active G.up a a := ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    constructor
    · rintro ⟨guard,_,empty,_⟩
      exact (empty a le_rfl le_self_add
        (Ten.occupied_time G (Tr := Tr) (w := w) (x := x) (a := a) (j := true) guard now)).elim
    · rintro ⟨guard,_,empty,_⟩
      exact (empty a le_rfl le_self_add
        (Ten.occupied_time G (Tr := Tr) (w := w) (x := x) (a := a) (j := true) guard now)).elim
  | trans =>
    have near (t : Time) (j : Bool) :
        ((_root_.Gacs.Paper.Ten.neighborhood (firstAlphabet sleep fit) 1 (atTime (Ten.mark G Tr w) t) x).side j) =
          ((_root_.Gacs.Paper.Ten.neighborhood (_root_.Gacs.Paper.Ten.base q) 1 (atTime (Ten.mark G Tr w) t) x).side j) := by
      change (_root_.Gacs.Paper.Ten.port (firstAlphabet sleep fit) 1 _ x j).1 = (_root_.Gacs.Paper.Ten.port (_root_.Gacs.Paper.Ten.base q) 1 _ x j).1
      by_cases h : ∃ y, _root_.Gacs.Paper.Ten.neighbor (_root_.Gacs.Paper.Ten.base q) 1 (atTime (Ten.mark G Tr w) t) x j y
      · have h' : ∃ y, _root_.Gacs.Paper.Ten.neighbor (firstAlphabet sleep fit) 1 (atTime (Ten.mark G Tr w) t) x j y := h
        rw [_root_.Gacs.Paper.Ten.port,_root_.Gacs.Paper.Ten.port,dite_eq_left h,dite_eq_left h']
        rfl
      have h' : ¬∃ y, _root_.Gacs.Paper.Ten.neighbor (firstAlphabet sleep fit) 1 (atTime (Ten.mark G Tr w) t) x j y := h
      rw [_root_.Gacs.Paper.Ten.port,_root_.Gacs.Paper.Ten.port,dite_eq_right h,dite_eq_right h']
      rfl
    have same (t : Time) (z : Base q) :
        _root_.Gacs.Paper.Ten.produced (firstAlphabet sleep fit) (_root_.Gacs.Paper.Ten.baseTr Tr)
          (_root_.Gacs.Paper.Ten.neighborhood (firstAlphabet sleep fit) 1 (atTime (Ten.mark G Tr w) t) x) z ↔
        _root_.Gacs.Paper.Ten.produced (_root_.Gacs.Paper.Ten.base q) (_root_.Gacs.Paper.Ten.baseTr Tr) (_root_.Gacs.Paper.Ten.neighborhood (_root_.Gacs.Paper.Ten.base q) 1 (atTime (Ten.mark G Tr w) t) x) z := by
      unfold _root_.Gacs.Paper.Ten.produced _root_.Gacs.Paper.Ten.clean _root_.Gacs.Paper.Ten.baseTr
      rw [funext (near t)]
      exact Iff.rfl
    exact and_congr Iff.rfl (or_congr (exists_congr fun u => exists_congr fun v => and_congr Iff.rfl
      (not_congr (exists_congr fun t => and_congr Iff.rfl (and_congr Iff.rfl (same t _))))) Iff.rfl)
  | _ => exact Iff.rfl

end
end Moved.Gacs.Paper.Eleven
