module

public import Cont.Refill
public import Cont.Band
public import Cont.Spaced
public import Cont.Slowage
public import Cont.Rollover

/-! **A whole row which loses its centre becomes bare, or it is young soon.** It is whole again after a constant time or it becomes bare.
In the first case its ages are in the band, the new centre does not carry the retire bit at the end of a period, so it is not retired, and
the row rolls over. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section step
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

/-- In the last R ages a clear retire bit stays clear. -/
theorem bit_stays (f : Follows i z) (m : i.center.2.kind = .member) (m' : z.kind = .member) {R : ℕ} (R3 : R < 3*s.Q)
    (hi : s.U ≤ (cells i).center.age.val+R) (off : (cells i).center.doomed = false) :
    z.core.val.age.val = 0 ∨ z.core.val.doomed = false := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  have shape : s.U = s.stop+4*s.Q := rfl
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  swap
  · rw [e] at eq
    exact .inl (congrArg (fun h => h.age.val) eq)
  rw [e] at eq
  have dd : z.core.val.doomed = if Control.decision i then i.center.2.result.doomed else headDoom i := congrArg Head.doomed eq
  have no : ¬Control.decision i := by
    intro d
    have e := d.1
    unfold Level.stop Level.growing at shape
    omega
  right
  rw [dd,ite_eq_right no]
  refine headDoom_false i ?_
  rw [end_retained i (by omega)]
  exact off

end step

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m w₀ b m₀ : ℕ}

/-- A row which has been whole for 2818 upper dwells is not frozen. -/
def Thaws (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop := ∀ m n, m+2818*highN j.s ≤ n → n ≤ N → (∀ i, m ≤ i → i ≤ n → whole j z a i) →
  ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a n))).frozen.val = 0

/-- **The way a whole row breaks**: a member is retired on an exit site. -/
theorem Window.broken (W : Window j z a N) (early : highN j.s ≤ b+1) (bN : b+1 ≤ N) (w0 : w₀+highN j.s ≤ b+1)
    (c0 : 0 ≤ k) (cQ : k < j.s.Q)
    (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i) (off : ¬claim j z k (date a (b+1))) :
    ∃ u, Call j z a k u (b+1) ∧ retires j z k (date a u) ∧ ¬member j.A (pt j z k) (date a (b+1)) := by
  have two := two_le j
  have H := highN_pos j
  have cb := whole.claims (row b (by omega) le_rfl) c0 cQ
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := b) (fun e => off (by
    unfold claim member Stage.markAt at cb ⊢; rwa [e]))
  obtain ⟨u,C⟩ := W.call_of (k := k) (n := b) (by omega) (by omega) early bN sw (.inl cb.1)
  have S := C.spread
  have un := C.lt
  have held := S.2.2.1 b (by omega) (by omega)
  have cu : claim j z k (date a u) := by
    unfold claim member Stage.markAt at cb ⊢
    rwa [held] at cb
  refine ⟨u,C,?_,W.lost c0 cQ bN C cu off⟩
  rcases W.dead c0 cQ bN C cu off with r|⟨dir,inn,nt⟩
  · exact r
  exfalso
  apply nt
  cases dir
  · have k1 : 0 < k := by simpa [SteadyBirth.inner] using inn
    exact row u (by omega) (by omega) (k-1) (by omega) (by omega)
  · have k1 : k < (j.s.Q:ℤ)-1 := by simpa [SteadyBirth.inner] using inn
    exact row u (by omega) (by omega) k c0 k1

/-- **Before the cut the row is in the band.** The site k is the one which is retired. -/
theorem Window.band_before (W : Window j z a N) (S : Ext.Site j (pt j z k) a N) (early : highN j.s ≤ w₀) (bN : b+1 ≤ N)
    (w0 : w₀+highN j.s ≤ b+1) (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i)
    (cold : ∀ i, w₀ ≤ i → i ≤ b → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0) (size : 1000 ≤ j.s.Q)
    {x : Bool} (ex : k = exitSite j x)
    (off : ¬claim j z k (date a (b+1))) (i : ℕ) (wi : w₀ ≤ i) (ni : b+1 ≤ i+highN j.s) (ib : i < b+1) :
    banded j z a 400 (j.s.Q+3) i := by
  obtain ⟨c0,cQ,near₀,near₁⟩ := exit_span size x
  rw [← ex] at c0 cQ near₀ near₁
  obtain ⟨u,C,r,_⟩ := W.broken (by omega) bN w0 c0 cQ row off
  have Sp := C.spread
  have un := C.lt
  have H := highN_pos j
  have top : rowAge j z a k u = j.s.U-1 := r.2.1.1
  have rat := ratio j.s
  have high : j.s.U ≤ rowAge j z a k i+3 := by
    rcases le_total i u with q|q
    · have := W.slow_by S (by omega) c0 cQ q (by omega) (fun i' x y => whole.claims (row i' (by omega) (by omega)) c0 cQ)
        (fun i' x y => cold i' (by omega) (by omega)) (r := 2) (by omega)
      omega
    · have : rowAge j z a k i = rowAge j z a k u := by unfold rowAge; rw [Sp.2.2.1 i q ib]
      omega
  intro k' c
  have sp := claim_span c
  have ha := abs_cases (k'-k)
  have hc := abs_cases (k'-center j.s)
  have := profile (row i wi (by omega)) c0 cQ high (|k'-k|).toNat k' sp.1 sp.2 (by omega)
  omega

/-- The time in which a cut is decided. -/
def cutN (j : Stage p d) : ℕ := 1000000000*(j.s.Q*highN j.s)

/-- The time in which a cut row is whole again. -/
def healN (j : Stage p d) : ℕ := 8151000000000*highN j.s

/-- The numbers of one cut. -/
theorem cut_sums {q h V : ℕ} (H0 : 0 < h) (wide : 160000000000000000 ≤ q) (hV : V = 221*(3200007*h+4*h+2+(6000*h+4*h+2))) :
    0 < (q-3)*h ∧ 1000000000*(q*h)+2*h+1 ≤ 1000000001*((q-3)*h) ∧ (q+Erosion.price 10 (12*1000000001))*V+1 < 1000000000*(q*h) ∧
      8640*V ≤ (q-3)*h ∧ 11504*V+2+3*h ≤ 8151000000000*h := by
  have x1 := Nat.mul_le_mul_right h wide
  have x2 : (q-3)*h+3*h = q*h := by rw [← Nat.add_mul]; congr 1; omega
  have V1 : V ≤ 708530199*h := by omega
  have p1 : Erosion.price 10 (12*1000000001) = 1432+4320*1000000001 := by unfold Erosion.price; ring
  have c2 : (q+(1432+4320*1000000001))*V ≤ 708530199*(q*h)+(1432+4320*1000000001)*(708530199*h) :=
    (Nat.mul_le_mul_left _ V1).trans (le_of_eq (by ring))
  rw [p1]
  generalize q*h = x at *
  generalize (q-3)*h = y at *
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- **A whole row breaks at an exit site.** -/
theorem Window.breaks (W : Window j z a N) (late : 43*highN j.s ≤ w₀) (w0 : w₀+highN j.s ≤ b) (bN : b+1 ≤ N)
    (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i) (size : 1000 ≤ j.s.Q) (bad : ¬whole j z a (b+1)) :
    ∃ x, ¬claim j z (exitSite j x) (date a (b+1)) := by
  by_contra! on
  refine bad (W.whole_run late (m₀ := b) w0 (fun i x y => row i x y) (Nat.le_succ b) bN (fun i x y q => ?_) (b+1) (by omega) le_rfl)
  rcases Nat.lt_or_ge b i with l|l
  · rw [show i = b+1 by omega]; exact on q
  · exact whole.claims (row i (by omega) l) (exit_span size q).1 (exit_span size q).2.1

/-- A spared exit site stands at the next date. -/
theorem Window.stands_on (W : Window j z a N) (w0 : w₀+highN j.s ≤ b+1) (bN : b+1 ≤ N)
    (row : ∀ i, w₀ ≤ i → i ≤ b → whole j z a i) (size : 1000 ≤ j.s.Q) {x : Bool} {R : ℕ} (R1 : 1 ≤ R)
    (sp : ∀ i, b+1 ≤ i+highN j.s → i ≤ b → spared j z (exitSite j x) a R i) : claim j z (exitSite j x) (date a (b+1)) := by
  by_contra off
  obtain ⟨u,C,r,_⟩ := W.broken (w₀ := w₀) (by omega) bN w0 (exit_span size x).1 (exit_span size x).2.1 row off
  have S := C.spread
  have un := C.lt
  exact (sp u (by omega) (by omega)).stays R1 r

/-- The lift is small: at most 401+Q/100 after two heals, and about 5·10⁹·Q while the cut is decided. -/
theorem lift_small (j : Stage p d) (wide : 160000000000000000 ≤ j.s.Q) {s n : ℕ} :
    (n ≤ s+5*healN j → 200*liftN j 400 s n ≤ j.s.Q) ∧ (n ≤ s+cutN j+5*healN j → liftN j 400 s n ≤ 5000000001*j.s.Q) := by
  have H := highN_pos j
  have pos := lag_pos j.s
  have rat := ratio j.s
  have four : lowN j.s ≤ 4*lagN j.s := by unfold lagN; omega
  have key (x c : ℕ) (h : x ≤ c*highN j.s) : x/lagN j.s ≤ 5*c := by
    apply Nat.div_le_of_le_mul
    calc x ≤ c*highN j.s := h
      _ ≤ c*(5*lagN j.s) := Nat.mul_le_mul_left _ (by omega)
      _ = lagN j.s*(5*c) := by ring
  unfold liftN healN cutN
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have := key (n-s) (5*8151000000000) (by omega)
    omega
  · have := key (n-s) (1000000000*j.s.Q+5*8151000000000) (by
      have : (1000000000*j.s.Q+5*8151000000000)*highN j.s = 1000000000*(j.s.Q*highN j.s)+5*(8151000000000*highN j.s) := by ring
      omega)
    omega

end
end Gacs.Paper.SteadyBirth
