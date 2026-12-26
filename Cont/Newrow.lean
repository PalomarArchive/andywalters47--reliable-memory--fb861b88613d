module

public import Cont.Firstword
public import Cont.Ink
public import Cont.Phantom2
public import Gacs.Paper.Gap15.Handover
public import Gacs.Paper.Frontier.LiftWord

/-! **A new row stands.** A base z near the guarded upper site x was bare. Then an arm converted and from date q on the row is whole
and low. The decoder captures the row (`new_capture`), its word is a printed newborn word (`Recent.converted`), so it is present, and
by the upper guard nothing hides it. So z stands at a date of the stretch. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open Gacs.Paper.Frontier.Cradle.Glass Gacs.Paper.Frontier.Cradle.Splice Gacs.Paper.Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

/-- The direct interval of z lies in the wide interval of x. -/
theorem direct_wide {B : ℕ} {x z w : ℤ} (low : x-2*(B:ℤ) ≤ z) (high : z ≤ x+2*(B:ℤ)) (h : w ∈ Ten.I B z false) :
    w ∈ Ten.I B x true := by
  rw [Ten.in_I] at h ⊢
  simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢
  omega

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z : ℤ} {A t c lo : Time}

/-- **The upper guard makes a base visible.** -/
theorem visible (init : j.startBirth) (G : guarded j.r j.h x A true) (low : x-2*(j.s.next.B:ℤ) ≤ z)
    (high : z ≤ x+2*(j.s.next.B:ℤ)) (l : A ≤ t) (h : t ≤ A+2*j.s.next.high) : Visible g j z t := by
  have G' : guarded j.r j.h z A false := fun u act ⟨y,yz,bad⟩ => G u act ⟨y,direct_wide low high yz,bad⟩
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular (j.guarded_handover (Assembly.receiver.room g) init)
  exact read_prior j.r j.h safe G' l h t le_rfl (lt_add_of_pos_right _ (lookback_pos j.s))

/-- A printed newborn word is present. -/
theorem asleep_present (d : Bool) : j.U.L.present (Frontier.Start.LiftSlot.asleep j.s d) :=
  (idle j.s.next d).property

/-- **The first word of a new row is a newborn letter.** -/
theorem new_word {s₀ : Time} (cap : captures j.r j.h z c) (R : Recent j z lo s₀ c) (F : FreshBody j z c) : firstWord j z c := by
  obtain ⟨d,word,_⟩ := R.converted cap.1.2.2 F
  have eq := (Nineteen.raw_at j.r j.h j.gridline cap).trans (Cradle.foundWord g j z c d word)
  have dorm : Frontier.Start.LiftSlot.asleep j.s (j.r.tracks.hue (Nineteen.block j.s j.L j.h z c)) ∈ j.U.L.latent := rfl
  exact ⟨(congrArg j.U.L.present eq).mpr (asleep_present _),(congrArg (· ∈ j.U.L.latent) eq).mpr dorm⟩

/-- No lower damage near the row between two dates. -/
def dryRow (j : Stage (Assembly.receiver.design g) g.val) (z : ℤ) (lo hi : Time) : Prop :=
  ∀ y ∈ Ten.I j.s.next.B z false, ∀ t, lo < t → t ≤ hi → j.h y t ∉ j.L.L.bad

theorem dryRow.survey {lo hi u v : Time} (D : dryRow j z lo hi) (old : 2*j.s.high ≤ u) (back : lo+attribSpan j.s ≤ v)
    (top : v+3*j.s.high ≤ hi) (span : v ≤ u+reachSpan j.s) : Survey j z u v := fun k kQ => by
  refine ⟨fun y near t t1 t2 => D y ?_ t ?_ (t1.trans top),old,span⟩
  · have eq : (j.s.next.B:ℤ) = j.s.Q*j.s.B := by rw [(limits j.s).1]; push_cast; rfl
    have B0 : (0:ℤ) ≤ j.s.B := by positivity
    have k1 : (k:ℤ)*j.s.B ≤ j.s.Q*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ.le) B0
    have k0 : (0:ℤ) ≤ (k:ℤ)*j.s.B := by positivity
    have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
    unfold Nineteen.place at near
    rw [Ten.in_I]
    simp only [Bool.false_eq_true,ite_false]
    rw [←eq] at k1
    have near' : 100*|y-(z+(k:ℤ)*j.s.B)| ≤ 9*(j.s.next.B:ℤ) := by linarith
    have a1 := neg_abs_le (y-(z+(k:ℤ)*j.s.B))
    have a2 := le_abs_self (y-(z+(k:ℤ)*j.s.B))
    constructor <;> linarith
  · exact lt_of_add_lt_add_right (back.trans_lt t2)

variable {a N s₀ m₀ q₁ q n : ℕ}

/-- **A new row is captured with a newborn letter.** All claims are there from date q₁ on, and from date q on the row is whole and low. -/
theorem new_row_present
    (wide : 160000000000000000 ≤ j.s.Q) (C : Clean j z a N) (nN : n ≤ N)
    (D : dryRow j z lo (date a n+3*j.s.high)) (back : lo+attribSpan j.s+400*j.s.high ≤ date a s₀) (warm : 2*j.s.high ≤ lo)
    (bare₀ : ∀ i, i ≤ m₀ → bare j z (date a i)) (look : 2*j.s.Q*highN j.s ≤ m₀) (mq : m₀ ≤ q)
    (long : q+settleDwells j.s*highN j.s+highN j.s ≤ n) (tight : n ≤ q₁+499*(j.s.Q*highN j.s))
    (near : date a n ≤ date a m₀+j.s.next.high) (sq : s₀+1200*(j.s.Q*highN j.s) ≤ q₁) (sm : s₀ ≤ m₀)
    (cold₀ : ∀ D, ¬Mark j z (date a s₀) D (12000*j.s.Q))
    (live : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → ∀ i, s₀ ≤ i → i ≤ n → (j.data (pt j z k) (date a i)).kind.live)
    (last : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ ∀ i, s₀ ≤ i → i < q₁ → (j.data (pt j z k) (date a i)).kind ≠ .member)
    (all : ∀ m, q ≤ m → m ≤ n → fresh j z a m) :
    ∃ c, date a q₁ ≤ c ∧ c ≤ date a n ∧ captures j.r j.h z c ∧ firstWord j z c := by
  have two := two_le j
  have H0 : 0 < highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have M0 : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
  have sQ : s₀ ≤ q := by omega
  have price : Fifteen.splitT Fifteen.paidIsland j.s.high ≤ attribSpan j.s := by
    refine le_trans ?_ (le_self_add.trans (inside_full j.s))
    have e : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    have b : Twelve.p₂ = 2838 := rfl
    have q1 : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
    unfold Fifteen.splitT Twelve.tau reachSpan
    rw [e,b,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    calc ((19668:ℕ):Time)*(((2838:ℕ):Time)+1) ≤ 10000000*6 := by norm_num
      _ ≤ 10000000*(j.s.Q:Time) := mul_le_mul_of_nonneg_left q1 zero_le
  have sound : ∀ i, q ≤ i → i ≤ n → unhurt j.s j.L j.h z (date a i) := fun i qi iN =>
    unhurt_of_dry D ((add_le_add_right price _).trans (le_self_add.trans (back.trans (date_le.mpr (by omega)))))
      (add_le_add_left (date_le.mpr iN) _)
  obtain ⟨c,c1,c2,cap⟩ := new_capture bare₀ look mq long near nN
    (fun v l h => (C.tests 0 (by omega) (by omega) v l h).2) sound all
  obtain ⟨e,rfl⟩ : ∃ e, c = date a e := by
    obtain ⟨m,rfl⟩ := grid_candidate j.r j.h z j.gridline cap.1
    refine ⟨m-a,?_⟩
    have : a+m₀ ≤ m := by unfold date at c1; exact_mod_cast c1
    unfold date
    rw [show a+(m-a) = m by omega]
  have me : m₀ ≤ e := date_le.mp c1
  have en : e ≤ n := date_le.mp c2
  obtain ⟨k₀,k0,kQ,old⟩ := last
  have qe : q₁ ≤ e := by
    by_contra! early
    refine old e (by omega) early ?_
    obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le k0
    exact (cap.1.2.2.2 r (show r < j.s.Q by omega)).2
  have unit (r : ℕ) : (r:Time)*(j.s.Q:Time)*j.s.high = ((r*(j.s.Q*highN j.s):ℕ):Time) := by
    push_cast
    rw [high_cast]
    ring
  have step {i k r : ℕ} (h : i+r*(j.s.Q*highN j.s) ≤ k) : date a i+(r:Time)*(j.s.Q:Time)*j.s.high ≤ date a k := by
    rw [unit,←date_add]
    exact date_le.mpr h
  have R : Recent j z (lo+attribSpan j.s) (date a s₀) (date a e) := {
    first := warm.trans le_self_add
    start := back
    late := step (r := 1033) (by omega)
    old := by
      have := unit 1200
      rw [show ((1200:ℕ):Time) = 1200 by norm_num] at this
      rw [this]
      unfold date
      have := C.warm
      exact_mod_cast (show 1200*(j.s.Q*highN j.s) < a+e by omega)
    strip := fun h1 h2 h3 h4 => D.survey (warm.trans (le_self_add.trans h2)) (h2.trans h3)
      (add_le_add_left (h1.trans c2) _) h4
    cold := cold₀ }
  have F : FreshBody j z (date a e) := by
    refine ⟨fun i iQ t te near' => ?_,?_⟩
    · have ts : date a s₀ ≤ t := le_of_add_le_add_right ((step (r := 1033) (by omega)).trans near')
      obtain ⟨m,m1,m2,_,same⟩ := grid_of (j := j) ts te
      have eq : j.data (pitch j z i) t = j.data (pt j z i) (date a m) := congrArg (fun y => (j.cell y).2) (same _)
      rw [eq]
      exact live i (by omega) (by omega) m m1 (by omega)
    · obtain ⟨r,rfl⟩ := Int.eq_ofNat_of_zero_le k0
      refine ⟨r,by omega,?_⟩
      have eq : date a e-500*(j.s.Q:Time)*j.s.high = date a (e-500*(j.s.Q*highN j.s)) := by
        refine tsub_eq_of_eq_add ?_
        have := unit 500
        rw [show ((500:ℕ):Time) = 500 by norm_num] at this
        rw [this,←date_add]
        congr 1
        omega
      rw [eq]
      exact old _ (by omega) (by omega)
  exact ⟨_,date_le.mpr qe,c2,cap,new_word cap R F⟩

end
end Gacs.Paper.SteadyBirth
