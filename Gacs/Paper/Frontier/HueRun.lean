module

public import Gacs.Paper.Frontier.HueReel
public import Gacs.Paper.Frontier.HueSpan

/-! §§14.6, 14.8, 14.16, 21.12. A front in the film of a clean window. Every loss of the front cell changes the grid. Apart from the first two
losses, in the phase before or after a loss the front cell hangs on an arm or a member which may still send. -/

@[expose] public section

namespace Gacs.Paper.Frontier.HueFilm
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus Cradle.Splice Control FirstHue
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {p : Design} {δ : ℝ} (r : Stage p δ)

/-- A clean window without arms and members of the wrong color, seen from the side σ. The outer side is J. -/
structure Run (σ : ℤ) (J M : Bool) (lo hi lo' hi' : ℤ) (n : ℕ) (T : ℕ → Time) : Prop where
  sign : (σ = 1 ∧ J = true) ∨ (σ = -1 ∧ J = false)
  reel : Reel r lo hi n T
  up : r.s.n ≠ 0
  late : 4*r.M.P.upper ≤ T 0
  init : r.startBirth
  funds : Gap15.funded r.s
  win : ∀ z, lo' ≤ z → z ≤ hi' → lo ≤ σ*z-8*r.M.B ∧ σ*z+8*r.M.B ≤ hi
  guard : ∀ z, lo' ≤ z → z ≤ hi' → ∀ y, |y-σ*z| ≤ 8*(r.M.B:ℤ) → ∀ a ≤ T n, Fourteen.guard r.M r.h y a true
  cover : ∀ z, lo' ≤ z → z ≤ hi' → ∀ w, T 0 < w → w ≤ T n → r.present (σ*z) w → ¬Ten.isolatedBefore r.M.L r.M.B r.h (σ*z) w
  tame : ∀ z, lo' ≤ z → z ≤ hi' → ∀ y, |y-σ*z| ≤ 8*(r.M.B:ℤ) → ∀ w ≤ T n, (r.data y w).core.val.color ≠ M → ¬Kind.solid (r.data y w).kind

variable {r} {σ : ℤ} {J M : Bool} {lo hi lo' hi' : ℤ} {n : ℕ} {T : ℕ → Time} (R : Run r σ J M lo hi lo' hi' n T)

theorem Run.width (_ : Run r σ J M lo hi lo' hi' n T) : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width

theorem Run.pos (_ : Run r σ J M lo hi lo' hi' n T) : 0 < r.M.P.upper := r.M.P.pos.trans_le r.M.P.ordered

include R

theorem Run.pm : σ = 1 ∨ σ = -1 := R.sign.imp (·.1) (·.1)

theorem Run.start : r.M.P.upper ≤ T 0 := (le_mul_of_one_le_left zero_le (by norm_num)).trans R.late

def Run.film : Films (r.M.B:ℤ) n :=
  R.reel.film R.pm R.up R.start M lo' hi' (fun z a b => by have := R.win z a b; have := R.width; omega)
    (fun z a b y hy => R.guard z a b y (by have := R.width; omega)) R.cover

theorem Run.outer {x y : ℤ} : Ten.nearSide r.M.B x J y ↔ σ*x < σ*y ∧ σ*y < σ*x+2*r.M.B := by
  rcases R.sign with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> intro h <;>
    constructor <;> omega

theorem Run.inner {x y : ℤ} : Ten.nearSide r.M.B x (!J) y ↔ σ*x-2*r.M.B < σ*y ∧ σ*y < σ*x := by
  rcases R.sign with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Ten.nearSide,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> intro h <;> constructor <;> omega

theorem Run.shift (x : ℤ) : σ*(Ten.shift x J r.M.B) = σ*x+r.M.B := by
  rcases R.sign with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [Ten.shift]
  simp [Ten.shift]
  ring

/-- Two cells at one date. -/
theorem Run.legal {x y : ℤ} {v : Time} (a : r.present x v) (b : r.present y v) (lt : σ*x < σ*y) : σ*x+r.M.B ≤ σ*y := by
  have legal := r.ground.regular.legal v
  rcases R.pm with rfl|rfl
  · have := legal _ _ a b (by linarith)
    change x+(r.M.B:ℤ) ≤ y at this
    linarith
  have := legal _ _ b a (by linarith)
  change y+(r.M.B:ℤ) ≤ x at this
  linarith

/-- A place of the window keeps its color as long as it is occupied. -/
theorem Run.keep {c x : ℤ} (l : lo' ≤ c) (h : c ≤ hi') (near : |x-σ*c| ≤ 8*(r.M.B:ℤ)) {a b : Time} (ab : a ≤ b) (bn : b ≤ T n)
    (on : ∀ q, a ≤ q → q ≤ b → r.present x q) : (r.data x b).core.val.color = (r.data x a).core.val.color :=
  r.keep_hue R.up ab (fun u _ ub => R.guard c l h x near u (ub.trans bn)) on

theorem Run.near {c x : ℤ} (k : ℤ) (a : -k ≤ σ*x-c) (b : σ*x-c ≤ k) : |x-σ*c| ≤ k := by
  rw [abs_le]
  rcases R.pm with rfl|rfl <;> constructor <;> linarith

theorem Run.still {i : ℕ} (hin : i < n) {c x : ℤ} (l : lo' ≤ c) (h : c ≤ hi') (near : |x-σ*c| ≤ 8*(r.M.B:ℤ)) {v : Time}
    (a : T i ≤ v) (b : v < T (i+1)) : r.h x v = r.h x (T i) := by
  have := R.win c l h
  rw [abs_le] at near
  exact R.reel.still hin (by omega) (by omega) a b

variable {m k : ℕ} {a e : ℤ} {q c : ℕ → ℤ} (X : R.film.Front m k a e q c) (kn : k ≤ n) (la : lo'+r.M.B ≤ a) (eh : e+8*r.M.B ≤ hi')
include X kn la eh

omit kn in
theorem Run.range {i : ℕ} (mi : m ≤ i) (ik : i < k) : lo' ≤ c i ∧ c i ≤ hi' ∧ lo' ≤ q i := by
  have w := R.width
  have b := X.cap i mi ik.le
  have p := (X.pair i mi ik.le).lt
  have L := X.link i mi ik
  have low := L.low
  have f := X.floor (i+1) (by omega) ik
  omega

omit kn la eh in
/-- Where the front cell does not fall, it stays or steps back to a newborn cell. -/
theorem Run.steady {i : ℕ} (mi : m ≤ i) (ik : i < k) (g : R.film.good (i+1) (c i)) :
    c (i+1) = c i ∨ c (i+1) = c i-r.M.B ∧ ¬R.film.good i (c (i+1)) := by
  rcases (X.link i mi ik).stay g with h|h
  · exact .inl h.symm
  exact .inr ⟨by omega,h.2⟩

/-- Beside the front only the other color stands on the inner side. -/
theorem Run.face {i : ℕ} (mi : m ≤ i) (ik : i < k) {v : Time} (a : T i ≤ v) (b : v < T (i+1)) {y : ℤ}
    (near : Ten.nearSide r.M.B (σ*c i) (!J) y) (on : r.present y v) : (r.data y v).core.val.color ≠ M := by
  intro hue
  obtain ⟨l,h,_⟩ := R.range X la eh mi ik
  have w := R.width
  rw [R.inner,flip R.pm] at near
  have P := X.pair i mi ik.le
  have st := R.still (x:=y) (by omega) l h (R.near (8*r.M.B) (by omega) (by omega)) a b
  have good : R.film.good i (σ*y) := by
    change Tinted r M (σ*(σ*y)) (T i)
    rw [flip R.pm]
    refine ⟨?_,?_⟩
    · change r.M.L.present (r.h y (T i)); rw [←st]; exact on
    rw [←st]; exact hue
  have lt := P.lt
  rcases lt_trichotomy (σ*y) (q i) with o|o|o
  · have h₁ := R.film.legal i (by omega) _ _ (.inr good) (.inl P.bad) o
    have h₂ := R.film.legal i (by omega) _ _ (.inl P.bad) (.inr P.good) lt
    omega
  · exact R.film.one i (by omega) _ P.bad (o ▸ good)
  exact (P.clear _ o near.2).2 good

/-- What is known at a loss of the front cell z: the read v and the cell x across the gap. -/
structure Fall (r : Stage p δ) (J M : Bool) (z x : ℤ) (v u : Time) : Prop where
  early : v < u
  lag : u < v+r.M.P.upper
  read : r.present z v
  hue : (r.data z v).core.val.color = M
  lat : (r.data z v).kind = .latent
  dying : (r.data z v).death.dying = true
  gone : ¬r.present z u
  flat : ∀ s, v ≤ s → s < u → r.h z s = r.h z v
  near : Ten.nearSide r.M.B z J x
  ink : (r.data x v).core.val.color = M
  stays : ∀ s, v ≤ s → s ≤ u → r.present x s
  cause : Calls r x v ∨ ((r.data x v).kind = .germ ∧ Control.able (r.data x v) J ∧ ∀ i, ¬hueMark (r.inputAt z v) i)

theorem Run.fall {i : ℕ} (mi : m ≤ i) (ik : i < k) (lost : ¬R.film.good (i+1) (c i)) :
    ∃ v x, Fall r J M (σ*c i) x v (T (i+1)) ∧ c i+r.M.B < σ*x ∧ σ*x < c i+2*r.M.B ∧
      (c (i+1) = σ*x ∨ c (i+1) = σ*x-r.M.B ∧ ¬R.film.good i (c (i+1))) := by
  obtain ⟨l,h,_⟩ := R.range X la eh mi ik
  have w0 := R.width
  have P := X.pair i mi ik.le
  have good : Tinted r M (σ*c i) (T i) := P.good
  have hin : i < n := by omega
  have lt := R.reel.lt i hin
  have top : T (i+1) ≤ T n := R.reel.mono hin le_rfl
  have here : |σ*c i-σ*c i| ≤ 8*(r.M.B:ℤ) := by simp [w0.le]
  have still {y : ℤ} (hy : |y-σ*c i| ≤ 8*(r.M.B:ℤ)) {q : Time} (a : T i ≤ q) (b : q < T (i+1)) : r.h y q = r.h y (T i) :=
    R.still hin l h hy a b
  have gone : ¬r.present (σ*c i) (T (i+1)) := by
    intro on
    refine lost ⟨on,?_⟩
    rw [←good.2]
    refine R.keep l h here lt.le top fun q a b => ?_
    rcases b.eq_or_lt with e|b
    · exact e ▸ on
    change r.M.L.present (r.h _ q)
    rw [still here a b]
    exact good.1
  obtain ⟨v,vu,lag,read,lat,step,flat⟩ := loss_read r lt (R.guard _ l h _ here _ top) good.1 (fun q a b => still here a b) gone
  have w1 : max v (T i) < T (i+1) := max_lt vu lt
  have hue : (r.data (σ*c i) v).core.val.color = M := by
    have a := flat _ (le_max_left v (T i)) w1
    have b := still here (le_max_right v (T i)) w1
    have e : r.data (σ*c i) v = r.data (σ*c i) (T i) := congrArg (fun s => (r.cell s).2) (a.symm.trans b)
    rw [e]; exact good.2
  have dist {j : Bool} {y : ℤ} (near : Ten.nearSide r.M.B (σ*c i) j y) : |y-σ*c i| ≤ 8*(r.M.B:ℤ) := by
    have := side_dist r near; omega
  obtain ⟨dying,x,near,off,ink,stays,cause⟩ := gap_loss (J:=J) R.init R.funds vu lag
    (fun y hy q qu => R.guard _ l h y (by omega) q (qu.trans top)) read lat step gone
    (by
      intro y near on
      by_cases all : ∀ q, v ≤ q → q ≤ T (i+1) → r.present y q
      · left
        have e := R.keep l h (dist near) (le_max_left v (T i)) (w1.le.trans top) (fun q a b => all q a (b.trans w1.le))
        rw [hue,←e]
        exact R.face X kn la eh mi ik (le_max_right _ _) w1 near (all _ (le_max_left _ _) w1.le)
      push Not at all
      exact .inr all)
    (by
      intro y hy on ne
      exact R.tame _ l h y (by omega) v (vu.le.trans top) (by rwa [hue] at ne))
  have near' := R.outer.mp near
  rw [flip R.pm] at near'
  have ne : σ*x ≠ c i+r.M.B := fun e => off (by
    have := R.shift (σ*c i)
    rw [flip R.pm,←e] at this
    have := congrArg (σ*·) this
    simp only [flip R.pm] at this
    exact this.symm)
  have on1 : R.film.good (i+1) (σ*x) := by
    change Tinted r M (σ*(σ*x)) (T (i+1))
    rw [flip R.pm]
    exact ⟨stays _ vu.le le_rfl,(R.keep l h (dist near) vu.le top stays).trans (ink.trans hue)⟩
  have wide : c i+r.M.B < σ*x := by
    have on0 : r.present x (max v (T i)) := stays _ (le_max_left _ _) w1.le
    have cz : r.present (σ*c i) (max v (T i)) := by
      change r.M.L.present (r.h _ _)
      rw [flat _ (le_max_left _ _) w1]; exact read
    have := R.legal cz on0 (by rw [flip R.pm]; exact near'.1)
    rw [flip R.pm] at this
    omega
  have L := X.link i mi ik
  obtain ⟨low,up⟩ := L.lost lost
  have P1 := X.pair (i+1) (by omega) ik
  have cap := X.cap (i+1) (by omega) ik
  have le1 : c (i+1) ≤ σ*x := by
    by_contra no
    exact (P1.clear _ (by omega) (by omega)).2 on1
  refine ⟨v,x,⟨vu,lag,read,hue,lat,dying,gone,flat,near,ink.trans hue,stays,cause⟩,wide,near'.2,?_⟩
  rcases le1.eq_or_lt with e|l1
  · exact .inl e
  right
  have s1 := R.film.legal (i+1) hin _ _ (.inr P1.good) (.inr on1) l1
  have fresh : ¬R.film.good i (c (i+1)) := by
    intro g
    have := R.film.legal i hin.le _ _ (.inr P.good) (.inr g) up
    omega
  refine ⟨?_,fresh⟩
  rcases R.film.goodBorn i hin (c (i+1)) (show lo' ≤ _ by omega) (show _ ≤ hi' by omega) P1.good with g|⟨y,e|e,_,now⟩
  · exact absurd g fresh
  · exfalso
    have := R.film.legal (i+1) hin _ _ (.inl P1.bad) (.inr P1.good) P1.lt
    rcases (show q (i+1) ≤ y by omega).eq_or_lt with e'|l'
    · exact R.film.one (i+1) hin _ P1.bad (e' ▸ now)
    exact (P1.clear y l' (by omega)).2 now
  rcases (show y ≤ σ*x by omega).eq_or_lt with e'|l'
  · omega
  have := R.film.legal (i+1) hin _ _ (.inr now) (.inr on1) l'
  omega

#print axioms Run.fall
end
end Gacs.Paper.Frontier.HueFilm
